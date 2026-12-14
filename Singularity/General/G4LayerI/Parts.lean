/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.General.G4LayerI.Kernels
import Singularity.Valuation.T6CompleteCase

/-!
# The cells and their parts

This file states the parts of a cell `(r, s)` with `2 ≤ s` (Volume 9, Definition 14.11.1, part 3 of the handbook): the complete part, the part `Z(r, s)` and the part `N(r, s)`. It proves that a valuation of the cell lies in exactly one part (Lemma 14.11.2, part 1), that `Z(1, s)` is empty (Lemma 14.11.2, part 2), and that the kernel K3 in dimension `m` is local uniformization on the parts `N(r, m - r)` with `1 ≤ r ≤ m - 2` and `Z(r, m - r)` with `2 ≤ r ≤ m - 2` (Lemma 14.11.2, part 3). Local uniformization on the parts `Z` and `N` is open for each `m ≥ 4`. This file does not prove it.

* Target: G4.3, G4.4.
* Handbook: Volume 10, Chapter 4; Volume 9, Definition 14.11.1 and Lemma 14.11.2.
* Status: statements, and Lemma 14.11.2, parts 1 to 3, proved. Local uniformization on the parts `Z(r, s)` and `N(r, s)` is open.
* Source: notes 01 and 10 of the target tree, issue #1262, tracking issue #1235.

## The parts

Let `k` be a field, let `K/k` be a field, and let `V` be a valuation subring of `K` that contains `k`, with value group `Γ`. The valuation is in the cell `(r, s)` (`InCell`) if `trdeg_k K = r + s`, `V` has rank 1 (Krull dimension 1), the residue field of `V` is algebraic over `k`, and the rational rank of `Γ` is `r`. This is the hypothesis of `Singularity.LocalUniformizationCellAlgClosed p r s`. Let `2 ≤ s`.

* `IsCompletePart`: the valuation is in the complete case (`Singularity.IsCompleteCase`).
* `IsPartZ`: `Γ` is finitely generated and the valuation is not in the complete case. A finitely generated `Γ` is `ℤ ^ r` (`IsPartZ.nonempty_valueGroup_linearEquiv`), so this is the condition `Γ ≅ ℤ ^ r` of the handbook.
* `IsPartN`: `Γ` is not finitely generated.

## The convention for `r = 1`

The part `Z(r, s)` is defined for each `r`, with the same condition. For `r = 1` it is empty over an algebraically closed field `k` when `K/k` is a function field: a valuation of rational rank 1 with residue field `k` and a finitely generated value group is in the complete case (Volume 9, Proposition 13.8.3, part 3, in Lean `Singularity.T6CompleteCase.isCompleteCase_iff_finite_of_rationalRank_eq_one`). This is `not_isPartZ_one`, and so `LocalUniformizationPartZ p 1 s` holds with no hypothesis (`localUniformizationPartZ_one`). The emptiness of `Z(1, s)` is a theorem here, not a part of the definition. So the open parts of dimension `m` are `Z(r, m - r)` for `2 ≤ r ≤ m - 2` and `N(r, m - r)` for `1 ≤ r ≤ m - 2`, and there are `2m - 5` of them (`Singularity/General/G4LayerI/PartCount.lean`).

## Main results

* `trichotomy_of_inCell`: Volume 9, Lemma 14.11.2, part 1. A valuation of a cell `(r, s)` with `2 ≤ s` of a function field lies in exactly one of the complete part, `Z(r, s)` and `N(r, s)`.
* `not_isPartZ_one`: Lemma 14.11.2, part 2. Over an algebraically closed field the part `Z(1, s)` is empty.
* `notCompleteCell_iff`: for `2 ≤ s`, the kernel K3 in the cell `(r, s)` (`Singularity.LocalUniformizationNotCompleteCell p r s`) is local uniformization on `Z(r, s)` and on `N(r, s)`.
* `notCompleteCell_one_iff`: for `r = 1`, it is local uniformization on `N(1, s)`.
* `kernelThreeInDim_iff_parts`: Lemma 14.11.2, part 3. `Singularity.General.KernelThreeInDim p m` is local uniformization on `N(r, m - r)` for `1 ≤ r ≤ m - 2` and on `Z(r, m - r)` for `2 ≤ r ≤ m - 2`.

## References

* Volume 9, Definition 13.8.1, Proposition 13.8.3, Lemma 13.9.1, Definition 14.11.1 and Lemma 14.11.2 of the handbook.
* [KK09] H. Knaf and F.-V. Kuhlmann, *Every place admits local uniformization in a finite extension of the function field*, Adv. Math. 221 (2009), Theorem 1.5.
-/

open IsLocalRing

universe u

namespace Singularity.General

section Parts

variable (k : Type*) {K : Type*} [Field k] [Field K] [Algebra k K]

/-- **The cell `(r, s)`** (Volume 9, Definition 13.1.4 of the handbook): `trdeg_k K = r + s`, the valuation subring `V` has rank 1 (Krull dimension 1), its residue field is algebraic over `k` (residue transcendence degree 0), and its value group has rational rank `r`. These are the hypotheses of `Singularity.LocalUniformizationCellAlgClosed p r s` on the valuation. -/
def InCell (r s : ℕ) (V : ValuationSubring K) [Algebra k V] : Prop :=
  Algebra.trdeg k K = (r + s : ℕ) ∧ ringKrullDim V = 1 ∧ residueTrdeg k V = 0 ∧ rationalRank V = r

/-- **The complete part of the cell `(r, s)`** (Volume 9, Definition 14.11.1, part 3 of the handbook): `V` is in the cell `(r, s)` with `2 ≤ s`, and it is in the complete case (`Singularity.IsCompleteCase`). Local uniformization on this part is [KK09, Theorem 1.5] (cited, `Singularity.LocalUniformizationCompleteCase`). -/
def IsCompletePart (r s : ℕ) (V : ValuationSubring K) [Algebra k V] : Prop :=
  InCell k r s V ∧ 2 ≤ s ∧ IsCompleteCase k V

/-- **The part `Z(r, s)`** (Volume 9, Definition 14.11.1, part 3 of the handbook): `V` is in the cell `(r, s)` with `2 ≤ s`, its value group is finitely generated (so it is `ℤ ^ r`, `IsPartZ.nonempty_valueGroup_linearEquiv`), and it is not in the complete case. The definition is the same for each `r`. Over an algebraically closed field the part `Z(1, s)` of a function field is empty (`not_isPartZ_one`, Lemma 14.11.2, part 2), so the open parts `Z` have `2 ≤ r`. -/
def IsPartZ (r s : ℕ) (V : ValuationSubring K) [Algebra k V] : Prop :=
  InCell k r s V ∧ 2 ≤ s ∧ Module.Finite ℤ (Additive V.ValueGroupˣ) ∧ ¬ IsCompleteCase k V

/-- **The part `N(r, s)`** (Volume 9, Definition 14.11.1, part 3 of the handbook): `V` is in the cell `(r, s)` with `2 ≤ s`, and its value group is not finitely generated. Such a valuation of a function field is not in the complete case (`IsPartN.not_isCompleteCase`). -/
def IsPartN (r s : ℕ) (V : ValuationSubring K) [Algebra k V] : Prop :=
  InCell k r s V ∧ 2 ≤ s ∧ ¬ Module.Finite ℤ (Additive V.ValueGroupˣ)

end Parts

section Statements

/-- **Local uniformization on the part `Z(r, s)`**: let `k` be an algebraically closed field with `CharP k p`, let `K/k` be a function field, and let `V` be a valuation of `K/k` in the part `Z(r, s)` (`IsPartZ`). Then `V` has local uniformization. It is a definition of a proposition, not an axiom. It is open for each prime `p`, each `r ≥ 2` and each `s ≥ 2`. For `r = 1` it holds, because `Z(1, s)` is empty (`localUniformizationPartZ_one`). For `s ≤ 1` it holds, because the part asks `2 ≤ s`. -/
def LocalUniformizationPartZ (p r s : ℕ) : Prop :=
  ∀ (k K : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K],
    IsFunctionField k K → ∀ (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K],
      IsPartZ k r s V → HasLocalUniformization k V

/-- **Local uniformization on the part `N(r, s)`**: let `k` be an algebraically closed field with `CharP k p`, let `K/k` be a function field, and let `V` be a valuation of `K/k` in the part `N(r, s)` (`IsPartN`). Then `V` has local uniformization. It is a definition of a proposition, not an axiom. It is open for each prime `p`, each `r ≥ 1` and each `s ≥ 2`. For `s ≤ 1` it holds, because the part asks `2 ≤ s`. -/
def LocalUniformizationPartN (p r s : ℕ) : Prop :=
  ∀ (k K : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K],
    IsFunctionField k K → ∀ (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K],
      IsPartN k r s V → HasLocalUniformization k V

end Statements

section Trichotomy

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {V : ValuationSubring K} [Algebra k V]
  [IsScalarTower k V K] {r s : ℕ}

omit [IsScalarTower k V K] in
/-- **The value group of the part `Z(r, s)` is `ℤ ^ r`.** A finitely generated value group of rational rank `r` is free of rank `r` (`Singularity.nonempty_valueGroup_linearEquiv_fin`). -/
theorem IsPartZ.nonempty_valueGroup_linearEquiv (h : IsPartZ k r s V) :
    Nonempty (Additive V.ValueGroupˣ ≃ₗ[ℤ] (Fin r → ℤ)) :=
  have := h.2.2.1
  nonempty_valueGroup_linearEquiv_fin V h.1.2.2.2

/-- **The part `N(r, s)` is outside the complete case.** In the complete case the value group is finitely generated (Volume 9, Proposition 13.8.3, part 1, `Singularity.T6CompleteCase.not_isCompleteCase_of_not_finite`). -/
theorem IsPartN.not_isCompleteCase (hK : IsFunctionField k K) (h : IsPartN k r s V) :
    ¬ IsCompleteCase k V :=
  T6CompleteCase.not_isCompleteCase_of_not_finite hK h.2.2

/-- **The trichotomy** (Volume 9, Lemma 14.11.2, part 1 of the handbook). Let `K/k` be a function field and let `V` be in the cell `(r, s)` with `2 ≤ s`. Then `V` lies in the complete part, in `Z(r, s)` or in `N(r, s)`, and in no two of them. The complete part and `N(r, s)` do not meet, because in the complete case the value group is finitely generated (`IsPartN.not_isCompleteCase`). -/
theorem trichotomy_of_inCell (hK : IsFunctionField k K) (h : InCell k r s V) (hs : 2 ≤ s) :
    (IsCompletePart k r s V ∨ IsPartZ k r s V ∨ IsPartN k r s V) ∧
      ¬ (IsCompletePart k r s V ∧ IsPartZ k r s V) ∧
      ¬ (IsCompletePart k r s V ∧ IsPartN k r s V) ∧
      ¬ (IsPartZ k r s V ∧ IsPartN k r s V) := by
  refine ⟨?_, fun ⟨hc, hz⟩ => hz.2.2.2 hc.2.2, fun ⟨hc, hn⟩ => hn.not_isCompleteCase hK hc.2.2,
    fun ⟨hz, hn⟩ => hn.2.2 hz.2.2.1⟩
  by_cases hc : IsCompleteCase k V
  · exact Or.inl ⟨h, hs, hc⟩
  · by_cases hfin : Module.Finite ℤ (Additive V.ValueGroupˣ)
    · exact Or.inr (Or.inl ⟨h, hs, hfin, hc⟩)
    · exact Or.inr (Or.inr ⟨h, hs, hfin⟩)

/-- **The part `Z(1, s)` is empty** (Volume 9, Lemma 14.11.2, part 2 of the handbook). Let `k` be algebraically closed and let `K/k` be a function field. A valuation of rational rank 1 with an algebraic residue field and a finitely generated value group is in the complete case (Volume 9, Proposition 13.8.3, part 3, `Singularity.T6CompleteCase.isCompleteCase_iff_finite_of_rationalRank_eq_one`). So no valuation lies in `Z(1, s)`. -/
theorem not_isPartZ_one [IsAlgClosed k] (hK : IsFunctionField k K) : ¬ IsPartZ k 1 s V :=
  fun h => h.2.2.2 ((T6CompleteCase.isCompleteCase_iff_finite_of_rationalRank_eq_one hK
    (by exact_mod_cast h.1.2.2.2) h.1.2.2.1).mpr h.2.2.1)

end Trichotomy

section KernelThree

variable {p r s m : ℕ}

/-- **Local uniformization on `Z(1, s)` holds**, because `Z(1, s)` is empty (`not_isPartZ_one`). This is the convention for `r = 1`: the part `Z(1, s)` is defined, and it is empty by a theorem. -/
theorem localUniformizationPartZ_one : LocalUniformizationPartZ.{u} p 1 s :=
  fun _ _ _ _ _ _ _ hK _ _ _ h => absurd h (not_isPartZ_one hK)

/-- **K3 in a cell is local uniformization on its parts `Z` and `N`** (Volume 9, Lemma 14.11.2, parts 1 and 3 of the handbook). Let `2 ≤ s`. Then `Singularity.LocalUniformizationNotCompleteCell p r s` holds if and only if local uniformization holds on `Z(r, s)` and on `N(r, s)`. A valuation of the cell outside the complete case lies in `Z(r, s)` or in `N(r, s)`, and a valuation of `N(r, s)` is outside the complete case (`IsPartN.not_isCompleteCase`). -/
theorem notCompleteCell_iff (hs : 2 ≤ s) :
    LocalUniformizationNotCompleteCell.{u} p r s ↔
      LocalUniformizationPartZ.{u} p r s ∧ LocalUniformizationPartN.{u} p r s := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro k K _ _ _ _ _ hK V _ _ hz
      obtain ⟨⟨htr, hV, h0, hr⟩, -, -, hc⟩ := hz
      exact h k K hK htr V hV h0 hr hc
    · intro k K _ _ _ _ _ hK V _ _ hn
      have hc := hn.not_isCompleteCase hK
      obtain ⟨⟨htr, hV, h0, hr⟩, -, -⟩ := hn
      exact h k K hK htr V hV h0 hr hc
  · rintro ⟨hz, hn⟩ k K _ _ _ _ _ hK htr V _ _ hV h0 hr hc
    by_cases hfin : Module.Finite ℤ (Additive V.ValueGroupˣ)
    · exact hz k K hK V ⟨⟨htr, hV, h0, hr⟩, hs, hfin, hc⟩
    · exact hn k K hK V ⟨⟨htr, hV, h0, hr⟩, hs, hfin⟩

/-- **K3 in a cell `(1, s)` is local uniformization on `N(1, s)`.** Let `2 ≤ s`. The part `Z(1, s)` is empty (`localUniformizationPartZ_one`), so `Singularity.LocalUniformizationNotCompleteCell p 1 s` holds if and only if local uniformization holds on `N(1, s)`. -/
theorem notCompleteCell_one_iff (hs : 2 ≤ s) :
    LocalUniformizationNotCompleteCell.{u} p 1 s ↔ LocalUniformizationPartN.{u} p 1 s :=
  (notCompleteCell_iff hs).trans ⟨And.right, fun h => ⟨localUniformizationPartZ_one, h⟩⟩

/-- **K3 in dimension `m` is local uniformization on its open parts** (Volume 9, Lemma 14.11.2, part 3 of the handbook). `Singularity.General.KernelThreeInDim p m` holds if and only if local uniformization holds on each part `N(r, s)` with `r + s = m`, `1 ≤ r` and `2 ≤ s`, and on each part `Z(r, s)` with `r + s = m`, `2 ≤ r` and `2 ≤ s`. These are the parts `N(r, m - r)` for `1 ≤ r ≤ m - 2` and `Z(r, m - r)` for `2 ≤ r ≤ m - 2`. The part `Z(1, m - 1)` is left out because it is empty (`localUniformizationPartZ_one`). -/
theorem kernelThreeInDim_iff_parts :
    KernelThreeInDim.{u} p m ↔
      (∀ r s : ℕ, r + s = m → 1 ≤ r → 2 ≤ s → LocalUniformizationPartN.{u} p r s) ∧
        (∀ r s : ℕ, r + s = m → 2 ≤ r → 2 ≤ s → LocalUniformizationPartZ.{u} p r s) := by
  constructor
  · intro h
    exact ⟨fun r s hrs hr hs => ((notCompleteCell_iff hs).mp (h r s hrs hr hs)).2,
      fun r s hrs hr hs => ((notCompleteCell_iff hs).mp (h r s hrs (by omega) hs)).1⟩
  · rintro ⟨hn, hz⟩ r s hrs hr hs
    refine (notCompleteCell_iff hs).mpr ⟨?_, hn r s hrs hr hs⟩
    rcases Nat.lt_or_ge r 2 with h1 | h2
    · obtain rfl : r = 1 := by omega
      exact localUniformizationPartZ_one
    · exact hz r s hrs h2 hs

end KernelThree

end Singularity.General
