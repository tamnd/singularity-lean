/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.DenseSubfield
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Basic.NNReal.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.RingTheory.Valuation.Basic

/-!
# The step by a `p`-th root

Let `k` be an algebraically closed field of characteristic `p` and let `F` be a field over `k` with a valuation `v`. This file states the step by a `p`-th root (UP) of Volume 9, Section 6.11 of the handbook. It also proves the part of Proposition 6.11.11, part 3, that is pure algebra: the set `S` of the good elements does not change when `s` is replaced by `c ^ p * s + b ^ p` with `c ≠ 0`.

The statement is Target T3 of the milestone HR2 (tamnd/singularity-lean#415) in the form of Problem 6.11.13 of Volume 9 of the handbook. Problem 6.11.13 is (UP) for `m ≥ 3`. The literature has no proof of it for `m ≥ 3`. Section 7.12 of the handbook gives a written proof (Theorem 7.12.7), and no reader outside the project has checked it. For `m ≤ 2` the handbook has (UP) only through quoted theorems: Remark 6.11.14, part 2, gets it from Theorem 3.48.7, Proposition 3.50.7 and Theorem 6.11.10, part 3. This file does not prove (UP) for any `m`. `Singularity.T3StepByPthRootProof.stepByPthRootProblem_holds` proves `StepByPthRootProblem p m` in Lean for each `p` and `m` (#1035), by the route of Section 7.12 of the handbook (Theorem 7.12.7).

The handbook uses the field `F(s^{1/p})` in an algebraic closure of `F`. This file uses its image `F^p(s)` under the Frobenius map `u ↦ u ^ p`. The field `F^p(s)` is a subfield of `F`, so no extension of `F` and no extension of `v` is necessary. The map `u ↦ u ^ p` is an isomorphism of fields from `F(s^{1/p})` onto `F^p(s)`. It takes the valuation of `F(s^{1/p})` to the restriction of `v` with each value raised to the power `p`. Since `k` is perfect, it maps `k` onto `k`. So it takes a rational coordinate system to a rational coordinate system. This isomorphism is not proved in the file (see "What is not proved").

The valuations are multiplicative, as in the other files of the repository. A larger additive value is a smaller multiplicative value. So the additive condition `ν(z - c) > γ` of the handbook is `v (z - c) < v y` here, with `y ≠ 0` and `v y = γ`.

## Main definitions

* `Singularity.pthPowers F p`: the subfield `F^p` of `F` that the `p`-th powers generate.
* `Singularity.pthPowerAdjoin p s`: the field `F^p(s)`, the subfield of `F` that the `p`-th powers and `s` generate.
* `Singularity.IsRationalCoordinateSystem k v E ζ`: the family `ζ : Fin (m + 1) → F` is a rational coordinate system of the subfield `E` for the restriction of `v`. The entries `ζ 0` and `ζ i.succ` are `T` and `X_{i+1}` of Definition 6.11.7.
* `Singularity.IsGoodElement k v p m s`: the element `s` is in the set `S` of Section 6.11. The element `s` is not a `p`-th power, and `F^p(s)` has a rational coordinate system with the same `m`.
* `Singularity.IsRationalCompleteField k v m`: the field `F` with the valuation `v` is a rational complete field of rational rank `m` (Definition 6.11.7).
* `Singularity.IsAnalyticRegime F p m`: the degree of `F` over `F^p` is `p ^ (m + 1)`.
* `Singularity.StepByPthRootStatement k p v m`: (UP) for the one field `F`. This is a definition of a proposition. This file does not prove it. `Singularity.T3StepByPthRootProof.stepByPthRootProblem_holds` proves it in Lean for each field.
* `Singularity.StepByPthRootProblem p m`: (UP) for all fields over all algebraically closed fields of characteristic `p`. Problem 6.11.13 is this statement for `m ≥ 3`. This file does not prove it. `Singularity.T3StepByPthRootProof.stepByPthRootProblem_holds` proves it in Lean for each `p` and `m`.

## Main results

* `Singularity.pthPowerAdjoin_pow_mul_add_pow`: if `c ≠ 0`, then `F^p(c ^ p * s + b ^ p) = F^p(s)`.
* `Singularity.forall_pow_ne_pow_mul_add_pow_iff`: in characteristic `p`, if `c ≠ 0`, then `c ^ p * s + b ^ p` is a `p`-th power if and only if `s` is a `p`-th power.
* `Singularity.isGoodElement_pow_mul_add_pow_iff`: in characteristic `p`, if `c ≠ 0`, then `c ^ p * s + b ^ p` is a good element if and only if `s` is a good element. This is the last claim of Proposition 6.11.11, part 3, of the handbook.
* `Singularity.isGoodElement_iff_of_pthPowerAdjoin_eq`: two elements that are not `p`-th powers and have the same field `F^p(s)` are both good or both not good. This is the first claim of Proposition 6.11.11, part 3, in the form of this file.
* Small facts: `pow_mem_pthPowerAdjoin`, `self_mem_pthPowerAdjoin`, `pthPowerAdjoin_le`, `pthPowers_le_pthPowerAdjoin`, `pthPowerAdjoin_pow`, `IsRationalCoordinateSystem.mem` and `IsGoodElement.forall_pow_ne`.

## The proof

The field `F^p(c ^ p * s + b ^ p)` is in `F^p(s)`, because `c ^ p`, `b ^ p` and `s` are in `F^p(s)`. Conversely, `s = (c ^ p * s + b ^ p - b ^ p) * (c ^ p)⁻¹`, so `s` is in `F^p(c ^ p * s + b ^ p)`. Both fields contain all `p`-th powers, so they are equal. In characteristic `p` the Frobenius map is additive. So `(c * x + b) ^ p = c ^ p * x ^ p + b ^ p` (`add_pow_char`) and `((y - b) * c⁻¹) ^ p = (y ^ p - b ^ p) * (c ^ p)⁻¹` (`sub_pow_char`). These two identities show that `c ^ p * s + b ^ p` is a `p`-th power if and only if `s` is a `p`-th power. The set `S` depends only on the field `F^p(s)` and on the condition that `s` is not a `p`-th power, so the two facts give the equivalence.

## The choices

* The field `k` is a field with `[Algebra k F]`, as in the other files of the repository. The field `k(ζ)` is `IntermediateField.adjoin k (Set.range ζ)`, seen as a subfield of `F`.
* The field `E` is a `Subfield F`. The condition `k(ζ) ≤ E` holds if and only if each `ζ i` is in `E` and `k` is in `E`. For `E = F^p(s)` and `k` perfect, `k` is in `E`. `IsRationalCoordinateSystem.mem` gives `ζ i ∈ E`.
* The values `v (ζ i.succ)` are nonzero, and they are multiplicatively independent: if `∏ i, v (ζ i.succ) ^ a i = 1` with `a : Fin m → ℤ`, then `a = 0`. The group of the nonzero values is ordered, so it has no torsion. So this condition is the linear independence over `ℚ` of the additive values `ν(X_i)`.
* Density is `Singularity.DenseSubfield` for the restriction `v.comap E.subtype` of `v` to `E`, and for `k(ζ)` as a subfield of `E`. The values `v y` with `y ∈ E` and `y ≠ 0` are the value group of `E`, as in the handbook.
* The valuation of `F` takes values in `ℝ≥0`. Together with the condition that some value is not `0` and not `1`, this is a valuation of rank one. Completeness is sequential completeness for `v`: each Cauchy sequence has a limit. The residue field is `k` if `v` is trivial on `k` and each element of value `1` differs from an element of `k` by an element of value less than `1`. The rational rank of the value group is `m` if a rational coordinate system exists and each nonzero value has a positive power in the group that the values `v (ζ i.succ)` generate.
* The analytic regime is `Module.finrank (pthPowers F p) F = p ^ (m + 1)`. If the degree is infinite, then `finrank` is `0`, and the condition is false.
* In `StepByPthRootProblem`, the number `p` is a prime, the field `k` is algebraically closed of characteristic `p`, and `k` and `F` are in one universe `u`. The hypothesis `p.Prime` excludes `p = 0`, for which the statement does not make sense.
* The condition `m ≥ 1` of the handbook is not a hypothesis. For `m = 0` each nonzero value has a positive power equal to `1`, so each nonzero value is `1`. The nontriviality condition is then false, and `StepByPthRootStatement` is true for trivial reasons. Problem 6.11.13 asks for `m ≥ 3`. It is the statement `∀ m, 3 ≤ m → StepByPthRootProblem p m`.
* The statement asks for a rational coordinate system of `F^p(s)` only. In the handbook, the field `F(s^{1/p})` is complete, its value group has the rational rank `m`, and its residue field is `k` without a hypothesis (the remark after (UP-rat)). So (UP) asks only for a rational coordinate system, as here.

## What is not proved

* (UP), that is `StepByPthRootStatement` and `StepByPthRootProblem`, is not proved in this file. `Singularity.T3StepByPthRootProof.stepByPthRootProblem_holds` proves `StepByPthRootProblem p m` for each `m` (#1035). The cases `m = 1` and `m = 2` also hold in the handbook through quoted theorems (Remark 6.11.14, part 2).
* The isomorphism `u ↦ u ^ p` from `F(s^{1/p})` onto `F^p(s)` is not proved. So the file does not prove that `IsGoodElement` is the condition of the handbook on `F(s^{1/p})`, and it does not prove that `StepByPthRootStatement` is the statement (UP) of the handbook.
* The file does not prove that `IsRationalCompleteField` is equivalent to Definition 6.11.7 of the handbook (for example, that sequential completeness is completeness of the uniform space).
* Parts 1, 2 and 4 to 6 of Proposition 6.11.11 are not proved. Part 3 is proved only in the form of this file, with `F^p(s)` in place of `F(s^{1/p})`.
* The relation to the statement `Singularity.LocalUniformizationWildCorankOne` (Theorem 6.11.10 of the handbook) is not proved.
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. Resolution of singularities in characteristic `p` in dimension 4 or more is open. This file does not prove them, and it does not prove a part of a proof of them.

## References

* The handbook, Volume 9, Section 6.11: Definition 6.11.7, the statement (UP), Proposition 6.11.11, Problem 6.11.13 and Remark 6.11.14.
* The handbook, Volume 9, Section 3.45, Definition 3.45.4 (dense subfields).
-/

open scoped NNReal

universe u

namespace Singularity

section PthPowers

variable {F : Type*} [Field F]

variable (F) in
/-- **The subfield of the `p`-th powers.** The subfield `F^p` of `F` that the elements `x ^ p` generate. For a field of characteristic `p` it is the set of the `p`-th powers. -/
def pthPowers (p : ℕ) : Subfield F :=
  Subfield.closure (Set.range fun x : F => x ^ p)

/-- **The field `F^p(s)`.** The subfield of `F` that the `p`-th powers and `s` generate. In characteristic `p`, it is the image of the field `F(s^{1/p})` of the handbook under the map `u ↦ u ^ p`. This fact is not proved here. -/
def pthPowerAdjoin (p : ℕ) (s : F) : Subfield F :=
  Subfield.closure (insert s (Set.range fun x : F => x ^ p))

/-- **A `p`-th power is in `F^p`.** For each `x`, the element `x ^ p` is in `pthPowers F p`. -/
theorem pow_mem_pthPowers (p : ℕ) (x : F) : x ^ p ∈ pthPowers F p := by
  have hx : x ^ p ∈ Set.range fun y : F => y ^ p := Set.mem_range_self x
  unfold pthPowers
  exact Subfield.subset_closure hx

/-- **A `p`-th power is in `F^p(s)`.** For each `x`, the element `x ^ p` is in `pthPowerAdjoin p s`. -/
theorem pow_mem_pthPowerAdjoin (p : ℕ) (s x : F) : x ^ p ∈ pthPowerAdjoin p s := by
  have hx : x ^ p ∈ insert s (Set.range fun y : F => y ^ p) :=
    Set.mem_insert_of_mem s (Set.mem_range_self x)
  unfold pthPowerAdjoin
  exact Subfield.subset_closure hx

/-- **The element `s` is in `F^p(s)`.** -/
theorem self_mem_pthPowerAdjoin (p : ℕ) (s : F) : s ∈ pthPowerAdjoin p s := by
  have hs : s ∈ insert s (Set.range fun y : F => y ^ p) := Set.mem_insert s _
  unfold pthPowerAdjoin
  exact Subfield.subset_closure hs

/-- **The field `F^p(s)` is the smallest such field.** If a subfield `K` contains `s` and each `p`-th power, then `F^p(s) ≤ K`. -/
theorem pthPowerAdjoin_le {p : ℕ} {s : F} {K : Subfield F} (hs : s ∈ K)
    (hK : ∀ x : F, x ^ p ∈ K) : pthPowerAdjoin p s ≤ K := by
  unfold pthPowerAdjoin
  exact Subfield.closure_le.mpr (Set.insert_subset_iff.mpr ⟨hs, Set.range_subset_iff.mpr hK⟩)

/-- **The field `F^p` is in `F^p(s)`.** -/
theorem pthPowers_le_pthPowerAdjoin (p : ℕ) (s : F) : pthPowers F p ≤ pthPowerAdjoin p s := by
  unfold pthPowers
  exact Subfield.closure_le.mpr (Set.range_subset_iff.mpr (pow_mem_pthPowerAdjoin p s))

/-- **The field `F^p(b ^ p)`.** If `s = b ^ p` is a `p`-th power, then `F^p(s) = F^p`. -/
theorem pthPowerAdjoin_pow (p : ℕ) (b : F) : pthPowerAdjoin p (b ^ p) = pthPowers F p :=
  le_antisymm (pthPowerAdjoin_le (pow_mem_pthPowers p b) (pow_mem_pthPowers p))
    (pthPowers_le_pthPowerAdjoin p (b ^ p))

/-- **The field `F^p(c ^ p * s + b ^ p)`.** Proposition 6.11.11, part 3, of Volume 9 of the handbook, the equality of the fields. If `c ≠ 0`, then `F^p(c ^ p * s + b ^ p) = F^p(s)`. The characteristic is arbitrary here. -/
theorem pthPowerAdjoin_pow_mul_add_pow (p : ℕ) {c : F} (hc : c ≠ 0) (s b : F) :
    pthPowerAdjoin p (c ^ p * s + b ^ p) = pthPowerAdjoin p s := by
  refine le_antisymm ?_ ?_
  · refine pthPowerAdjoin_le ?_ (pow_mem_pthPowerAdjoin p s)
    exact Subfield.add_mem _ (Subfield.mul_mem _ (pow_mem_pthPowerAdjoin p s c)
      (self_mem_pthPowerAdjoin p s)) (pow_mem_pthPowerAdjoin p s b)
  · refine pthPowerAdjoin_le ?_ (pow_mem_pthPowerAdjoin p (c ^ p * s + b ^ p))
    have hcp : c ^ p ≠ 0 := pow_ne_zero p hc
    have key : (c ^ p * s + b ^ p - b ^ p) * (c ^ p)⁻¹ = s := by
      rw [add_sub_cancel_right, mul_comm (c ^ p) s, mul_inv_cancel_right₀ hcp]
    have hmem : (c ^ p * s + b ^ p - b ^ p) * (c ^ p)⁻¹ ∈
        pthPowerAdjoin p (c ^ p * s + b ^ p) :=
      Subfield.mul_mem _ (Subfield.sub_mem _ (self_mem_pthPowerAdjoin p _)
        (pow_mem_pthPowerAdjoin p _ b)) (Subfield.inv_mem _ (pow_mem_pthPowerAdjoin p _ c))
    rw [key] at hmem
    exact hmem

/-- **The `p`-th powers and the change `s ↦ c ^ p * s + b ^ p`.** In characteristic `p`, if `c ≠ 0`, then `c ^ p * s + b ^ p` is a `p`-th power if and only if `s` is a `p`-th power. -/
theorem exists_pow_eq_pow_mul_add_pow_iff (p : ℕ) [Fact p.Prime] [CharP F p] {c : F}
    (hc : c ≠ 0) (s b : F) :
    (∃ x : F, x ^ p = c ^ p * s + b ^ p) ↔ ∃ x : F, x ^ p = s := by
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨(y - b) * c⁻¹, ?_⟩
    rw [mul_pow, sub_pow_char, hy, add_sub_cancel_right, inv_pow, mul_comm (c ^ p) s,
      mul_inv_cancel_right₀ (pow_ne_zero p hc)]
  · rintro ⟨x, hx⟩
    refine ⟨c * x + b, ?_⟩
    rw [add_pow_char, mul_pow, hx]

/-- **The non `p`-th powers and the change `s ↦ c ^ p * s + b ^ p`.** In characteristic `p`, if `c ≠ 0`, then `c ^ p * s + b ^ p` is not a `p`-th power if and only if `s` is not a `p`-th power. -/
theorem forall_pow_ne_pow_mul_add_pow_iff (p : ℕ) [Fact p.Prime] [CharP F p] {c : F}
    (hc : c ≠ 0) (s b : F) :
    (∀ x : F, x ^ p ≠ c ^ p * s + b ^ p) ↔ ∀ x : F, x ^ p ≠ s := by
  constructor
  · intro h x hx
    obtain ⟨y, hy⟩ := (exists_pow_eq_pow_mul_add_pow_iff p hc s b).mpr ⟨x, hx⟩
    exact h y hy
  · intro h x hx
    obtain ⟨y, hy⟩ := (exists_pow_eq_pow_mul_add_pow_iff p hc s b).mp ⟨x, hx⟩
    exact h y hy

end PthPowers

section CoordinateSystems

variable {k F Γ₀ : Type*} [Field k] [Field F] [Algebra k F]
  [LinearOrderedCommGroupWithZero Γ₀]

variable (k) in
/-- **A rational coordinate system.** Volume 9, Definition 6.11.7 of the handbook, the coordinate system, for a subfield `E` of `F` with the restriction of `v`. The family `ζ = (T, X_1, ..., X_m)` is indexed by `Fin (m + 1)`, with `ζ 0 = T` and `ζ i.succ = X_{i+1}`. The conditions are these: the field `k(ζ)` is in `E` (so each `ζ i` is in `E`), the family `ζ` is algebraically independent over `k`, the values `v (X_i)` are nonzero and multiplicatively independent, and `k(ζ)` is dense in `E` for the restriction of `v` to `E`. -/
def IsRationalCoordinateSystem (v : Valuation F Γ₀) (E : Subfield F) {m : ℕ}
    (ζ : Fin (m + 1) → F) : Prop :=
  (IntermediateField.adjoin k (Set.range ζ)).toSubfield ≤ E ∧ AlgebraicIndependent k ζ ∧
    (∀ i : Fin m, v (ζ i.succ) ≠ 0) ∧
    (∀ a : Fin m → ℤ, ∏ i, v (ζ i.succ) ^ a i = 1 → a = 0) ∧
    DenseSubfield (v.comap E.subtype)
      ((IntermediateField.adjoin k (Set.range ζ)).toSubfield.comap E.subtype)

/-- **The coordinates are in `E`.** Each entry of a rational coordinate system of `E` is in `E`. -/
theorem IsRationalCoordinateSystem.mem {v : Valuation F Γ₀} {E : Subfield F} {m : ℕ}
    {ζ : Fin (m + 1) → F} (h : IsRationalCoordinateSystem k v E ζ) (i : Fin (m + 1)) :
    ζ i ∈ E := by
  have hi : ζ i ∈ IntermediateField.adjoin k (Set.range ζ) :=
    IntermediateField.subset_adjoin k (Set.range ζ) (Set.mem_range_self i)
  exact h.1 ((IntermediateField.mem_toSubfield _ _).mpr hi)

variable (k) in
/-- **A good element.** The set `S` of Volume 9, Section 6.11 of the handbook, in the form of this file. The element `s` is not a `p`-th power, and the field `F^p(s)`, with the restriction of `v`, has a rational coordinate system with `m + 1` entries. The handbook asks this for the field `F(s^{1/p})`. The map `u ↦ u ^ p` takes `F(s^{1/p})` onto `F^p(s)`. This isomorphism is not proved here. -/
def IsGoodElement (v : Valuation F Γ₀) (p m : ℕ) (s : F) : Prop :=
  (∀ b : F, b ^ p ≠ s) ∧
    ∃ ζ : Fin (m + 1) → F, IsRationalCoordinateSystem k v (pthPowerAdjoin p s) ζ

variable {v : Valuation F Γ₀} {p m : ℕ}

/-- **A good element is not a `p`-th power.** -/
theorem IsGoodElement.forall_pow_ne {s : F} (hs : IsGoodElement k v p m s) :
    ∀ b : F, b ^ p ≠ s :=
  hs.1

/-- **Good elements with the same field `F^p(s)`.** If `s` is good, `F^p(s) = F^p(s')` and `s'` is not a `p`-th power, then `s'` is good. -/
theorem IsGoodElement.of_pthPowerAdjoin_eq {s s' : F} (hs : IsGoodElement k v p m s)
    (h : pthPowerAdjoin p s = pthPowerAdjoin p s') (hs' : ∀ b : F, b ^ p ≠ s') :
    IsGoodElement k v p m s' := by
  obtain ⟨-, ζ, hζ⟩ := hs
  refine ⟨hs', ζ, ?_⟩
  rw [← h]
  exact hζ

/-- **The set `S` depends only on `F^p(s)`.** Proposition 6.11.11, part 3, of Volume 9 of the handbook, the first claim, in the form of this file. If `s` and `s'` are not `p`-th powers and `F^p(s) = F^p(s')`, then `s` is good if and only if `s'` is good. -/
theorem isGoodElement_iff_of_pthPowerAdjoin_eq {s s' : F}
    (h : pthPowerAdjoin p s = pthPowerAdjoin p s') (hs : ∀ b : F, b ^ p ≠ s)
    (hs' : ∀ b : F, b ^ p ≠ s') : IsGoodElement k v p m s ↔ IsGoodElement k v p m s' :=
  ⟨fun H => H.of_pthPowerAdjoin_eq h hs', fun H => H.of_pthPowerAdjoin_eq h.symm hs⟩

/-- **The set `S` and the change `s ↦ c ^ p * s + b ^ p`.** Proposition 6.11.11, part 3, of Volume 9 of the handbook, the last claim. In characteristic `p`, if `c ≠ 0`, then `c ^ p * s + b ^ p` is good if and only if `s` is good. -/
theorem isGoodElement_pow_mul_add_pow_iff [Fact p.Prime] [CharP F p] {c : F} (hc : c ≠ 0)
    (s b : F) : IsGoodElement k v p m (c ^ p * s + b ^ p) ↔ IsGoodElement k v p m s := by
  constructor
  · intro H
    exact H.of_pthPowerAdjoin_eq (pthPowerAdjoin_pow_mul_add_pow p hc s b)
      ((forall_pow_ne_pow_mul_add_pow_iff p hc s b).mp H.1)
  · intro H
    exact H.of_pthPowerAdjoin_eq (pthPowerAdjoin_pow_mul_add_pow p hc s b).symm
      ((forall_pow_ne_pow_mul_add_pow_iff p hc s b).mpr H.1)

end CoordinateSystems

section Statement

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- **Sequential completeness.** Each Cauchy sequence for `v` has a limit for `v`. A sequence `a` is Cauchy if for each `ε > 0` there is `N` with `v (a i - a j) < ε` for all `i, j ≥ N`. -/
def IsSequentiallyComplete (v : Valuation F ℝ≥0) : Prop :=
  ∀ a : ℕ → F, (∀ ε : ℝ≥0, 0 < ε → ∃ N : ℕ, ∀ i j : ℕ, N ≤ i → N ≤ j → v (a i - a j) < ε) →
    ∃ x : F, ∀ ε : ℝ≥0, 0 < ε → ∃ N : ℕ, ∀ i : ℕ, N ≤ i → v (a i - x) < ε

variable (k) in
/-- **A rational complete field of rational rank `m`.** Volume 9, Definition 6.11.7 of the handbook, in multiplicative notation with values in `ℝ≥0`. The valuation is trivial on `k` and is not trivial on `F`, the field is complete for `v`, the residue field is `k`, the field has a rational coordinate system `ζ`, and each nonzero value has a positive power in the group that the values `v (ζ i.succ)` generate. The last two conditions say that the value group has the rational rank `m`. -/
def IsRationalCompleteField (v : Valuation F ℝ≥0) (m : ℕ) : Prop :=
  (∀ c : k, c ≠ 0 → v (algebraMap k F c) = 1) ∧ (∃ x : F, v x ≠ 0 ∧ v x ≠ 1) ∧
    IsSequentiallyComplete v ∧
    (∀ x : F, v x = 1 → ∃ c : k, v (x - algebraMap k F c) < 1) ∧
    ∃ ζ : Fin (m + 1) → F, IsRationalCoordinateSystem k v ⊤ ζ ∧
      ∀ x : F, x ≠ 0 → ∃ n : ℕ, 0 < n ∧
        ∃ a : Fin m → ℤ, v x ^ n = ∏ i, v (ζ i.succ) ^ a i

variable (F) in
/-- **The analytic regime.** Volume 9, Definition 6.11.7 of the handbook, the last sentence. The degree of `F` over the subfield `F^p` is `p ^ (m + 1)`. If the degree is infinite, then `Module.finrank` is `0`, and the condition is false. -/
def IsAnalyticRegime (p m : ℕ) : Prop :=
  Module.finrank (pthPowers F p) F = p ^ (m + 1)

variable (k) in
/-- **The step by a `p`-th root for one field.** The statement (UP) of Volume 9, Section 6.11 of the handbook, for the one valued field `(F, v)` over `k`, in the form of this file. If `F` is a rational complete field of rational rank `m` of the analytic regime, then each element `s` that is not a `p`-th power is good. This is a definition of a proposition. This file does not prove it. `Singularity.T3StepByPthRootProof.stepByPthRootProblem_holds` proves it in Lean for each `m`, by Volume 9, Theorem 7.12.7 of the handbook, with Proposition 7.12.27 for a finitely generated value group (Theorem 7.14.1, part 2). -/
def StepByPthRootStatement (p : ℕ) (v : Valuation F ℝ≥0) (m : ℕ) : Prop :=
  IsRationalCompleteField k v m → IsAnalyticRegime F p m →
    ∀ s : F, (∀ b : F, b ^ p ≠ s) → IsGoodElement k v p m s

end Statement

/-- **The step by a `p`-th root.** The statement (UP) of Volume 9, Section 6.11 of the handbook, in the form of this file: for each prime `p`, each algebraically closed field `k` of characteristic `p`, each field `F` over `k` and each valuation `v` of `F` with values in `ℝ≥0`, `StepByPthRootStatement k p v m` holds. Problem 6.11.13 of the handbook is this statement for `m ≥ 3`, and it is Target T3 of the milestone HR2. This is a definition of a proposition. This file does not prove it. `Singularity.T3StepByPthRootProof.stepByPthRootProblem_holds` proves it in Lean for each `p` and `m` (#1035), by Volume 9, Theorem 7.12.7 of the handbook, with Proposition 7.12.27 for a finitely generated value group (Theorem 7.14.1, part 2). -/
def StepByPthRootProblem (p m : ℕ) : Prop :=
  p.Prime → ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    (v : Valuation F ℝ≥0), StepByPthRootStatement k p v m

end Singularity
