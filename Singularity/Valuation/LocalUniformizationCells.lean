/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.Abhyankar.Basic
import Singularity.Valuation.ResidueTranscendenceReduction

/-!
# The cells of local uniformization by the type of the valuation

Let `K/k` be a function field of transcendence degree `n` and let `V` be a valuation of `K/k`. The valuation has three invariants: the rank, the rational rank `r` of the value group, and the transcendence degree `d` of the residue field over `k`. The inequality of Abhyankar gives `r + d ≤ n`, and `s = n - r - d` is the transcendence defect. This file splits local uniformization in transcendence degree `n` into cells by these invariants. For a valuation of rank 1 with a residue field that is algebraic over `k`, the cell is the pair `(r, s)` with `r + s = n`. The file proves that `1 ≤ r ≤ n` for each such valuation. Then it proves a conditional theorem: the reduction to rank 1, local uniformization in each transcendence degree less than `n`, and local uniformization in each cell `(r, s)` with `r + s = n` and `1 ≤ r` give local uniformization in transcendence degree `n`. In dimension 4 the cells are `(4, 0)`, `(3, 1)`, `(2, 2)` and `(1, 3)`. The file serves Target T6 of the milestone HR4: the table of the cells of dimension 4 with a status for each cell.

## Main definitions

* `Singularity.rationalRank`: the rational rank of `V`, the dimension over `ℚ` of `ℚ ⊗[ℤ] Γ`, as a cardinal.
* `Singularity.residueTrdeg`: the transcendence degree of the residue field of `V` over `k`, as a cardinal.
* `Singularity.LocalUniformizationRankOneInDim`: local uniformization in transcendence degree `n` for the valuations of rank 1.
* `Singularity.RankOneReductionInDim`: the reduction to rank 1 in transcendence degree `n`. This is a theorem of the literature, and it is a named hypothesis here.
* `Singularity.LocalUniformizationRankOneAlgebraicInDim`: local uniformization in transcendence degree `n` for the valuations of rank 1 with a residue field that is algebraic over `k`.
* `Singularity.LocalUniformizationCell`: local uniformization in the cell `(r, s)`.
* `Singularity.LocalUniformizationAbhyankarCell`: the cell `(n, 0)` of the Abhyankar valuations.
* `Singularity.LocalUniformizationDefectOneCell`: the cell `(r, 1)` of transcendence defect 1.

## Main results

* `Singularity.rationalRank_eq_rank_int`: the rational rank is the rank over `ℤ` of the value group.
* `Singularity.rationalRank_ne_zero_of_ringKrullDim_eq_one`: a valuation of rank 1 has a rational rank that is not 0.
* `Singularity.exists_rationalRank_eq_of_ringKrullDim_eq_one`: a valuation of rank 1 of a field of transcendence degree `n` has a rational rank `r` with `1 ≤ r ≤ n`.
* `Singularity.isAbhyankarValuation_iff_of_cell`: a valuation of the cell `(r, s)` is an Abhyankar valuation if and only if `s = 0`.
* `Singularity.localUniformizationCell_zero_left`: the cell `(0, s)` contains no valuation, so its statement is true.
* `Singularity.localUniformizationCell_of_localUniformizationInDim`: local uniformization in transcendence degree `r + s` gives the cell `(r, s)`.
* `Singularity.localUniformizationRankOneAlgebraicInDim_iff_cells`: the cells `(r, s)` with `r + s = n` and `1 ≤ r` together are local uniformization for the valuations of rank 1 with an algebraic residue field.
* `Singularity.localUniformizationInDim_of_cells`: the conditional theorem in transcendence degree `n`.
* `Singularity.localUniformizationFour_of_cells`: the conditional theorem in dimension 4, with the four cells by name.

## The proof

Let `V` be a valuation of rank 1, that is `dim V = 1`. If the rational rank of `V` is 0, then the rank over `ℤ` of the value group is 0. The value group is a totally ordered group, so it has no torsion, and a rank of 0 makes it trivial. Then each nonzero element of `V` has the value 1, so it is a unit, and `V` is a field. A field has dimension 0. This is a contradiction, so `r ≥ 1`. The inequality of Abhyankar (`Singularity.abhyankar_inequality`) gives `r ≤ trdeg_k K = n`, so `r` is a natural number at most `n`.

For the conditional theorem, the reduction to rank 1 asks for local uniformization of the valuations of rank 1 in each transcendence degree `m ≤ n`. For `m < n` the hypothesis in transcendence degree `m` gives it. For `m = n`, let `V` have rank 1. If the residue field has a transcendence degree that is not 0, then the reduction of `Singularity.hasLocalUniformization_of_trdeg_le_trdeg_residueField_add` (Volume 5, Corollary 3.1.3 of the handbook) and the hypotheses in transcendence degree less than `n` give local uniformization. If the residue field is algebraic over `k`, then `V` is in the cell `(r, n - r)` with `1 ≤ r ≤ n`, and the hypothesis on this cell gives local uniformization.

In dimension 4 the library proves the transcendence degrees 0 and 1 (`Singularity.localUniformizationInDim_zero`, `Singularity.localUniformizationInDim_one`). The theorem of Lipman (`Singularity.LocalUniformizationTrdegTwo`) and the theorem of Cossart and Piltant (`localUniformization_three`) are hypotheses for the transcendence degrees 2 and 3.

## The choices

The rational rank is `Module.rank ℚ (ℚ ⊗[ℤ] Additive V.ValueGroupˣ)`. This is the expression of `IsAbhyankarValuation` and of `Singularity.abhyankar_inequality`, so the inequality of Abhyankar applies with no conversion. The rank over `ℤ` of the additive value group is the same cardinal (`Singularity.rationalRank_eq_rank_int`), and the proof that `r ≥ 1` uses this form. The rank and the transcendence degree are cardinals, as in Mathlib. A cell is given by the equation `trdeg_k K = r + s` of natural numbers, so no subtraction occurs.

A valuation of rank 1 is a valuation subring `V` with `ringKrullDim V = 1`, as in `Singularity.IsOpenCaseValuation`. By `Singularity.ringKrullDim_eq_natCard_convexSubgroup_sub_one` this is the condition that the value group has exactly two convex subgroups. The residue field is algebraic over `k` when `residueTrdeg k V = 0`, as in `Singularity.LocalUniformizationZeroDimensionalInDim`. The Abhyankar predicate is `IsAbhyankarValuation` of the statement files. The field `k` is any field of characteristic `p`, as in `LocalUniformizationInDim`.

## What is not proved

This file proves only the case split. It does not prove local uniformization in dimension 4 or in any cell. Local uniformization in positive characteristic and dimension 4 is open.

* The cells `(3, 1)`, `(2, 2)` and `(1, 3)` of dimension 4 have transcendence defect `s ≥ 1`. In positive characteristic they are open problems. Some subclasses are known, for example the complete case of Knaf and Kuhlmann (2009) and the discrete valuations of rank 1 with residue field `k`, but these subclasses are not the cells.
* The cell `(4, 0)` is the Abhyankar case. Knaf and Kuhlmann [KK05] prove it when the residue field is separable over `k` (`localUniformization_abhyankar`), for example over a perfect field. The cell of this file asks for each field `k` of characteristic `p`, and the theorem of [KK05] is not in Lean. So the cell `(4, 0)` is a hypothesis here.
* The reduction to rank 1 (`Singularity.RankOneReductionInDim`) is a theorem of the literature (Novacoski and Spivakovsky [NS14]). Boxes B5 and A1 of the milestone S15 (#687) prove it from Volume 9, Proposition 3.43.8 of the handbook (`Singularity.T6RankReduction.rankOneReductionInDim_holds`). That file imports this one, so in this file it is still a named hypothesis. This file does not check that the hypotheses of [NS14] match this form exactly: [NS14] work with a class of local rings, and the ground field and the form of local uniformization in [NS14] can differ from those of `LocalUniformizationInDim`.
* The theorems of Lipman and of Cossart and Piltant in transcendence degree 2 and 3 are hypotheses in dimension 4.
* The reduction to an algebraic residue field is the proved theorem `Singularity.hasLocalUniformization_of_trdeg_le_trdeg_residueField_add`. The inequality `1 ≤ r ≤ n` is proved here, with the proved inequality of Abhyankar. These two steps are not hypotheses.

## References

* Volume 3, Theorem 2.1.5 of the handbook (the inequality of Abhyankar) and Corollary 2.1.6 (the invariants are at most the transcendence degree).
* Volume 5, Corollary 3.1.3 of the handbook (valuations with a residue field of large transcendence degree).
* [Abh56] S. Abhyankar, *On the valuations centered in a local domain*, Amer. J. Math. 78 (1956).
* [KK05] H. Knaf and F.-V. Kuhlmann, *Abhyankar places admit local uniformization in any characteristic*, Ann. Sci. École Norm. Sup. 38 (2005).
* [NS14] J. Novacoski and M. Spivakovsky, *Reduction of local uniformization to the rank one case*, in: Valuation theory in interaction, EMS Series of Congress Reports (2014).
* [Zar40] O. Zariski, *Local uniformization on algebraic varieties*, Ann. of Math. 41 (1940).
-/

open IsLocalRing TensorProduct

universe u

namespace Singularity

section Invariants

variable {K : Type*} [Field K]

/-- The rational rank of the valuation subring `V`: the dimension over `ℚ` of `ℚ ⊗[ℤ] Γ`, where `Γ` is the value group of `V` in additive notation. This is a cardinal.

This is the expression of `IsAbhyankarValuation` and of `Singularity.abhyankar_inequality`, so the inequality of Abhyankar applies to it with no conversion. `Singularity.rationalRank_eq_rank_int` shows that it is the rank over `ℤ` of `Γ`, that is the largest number of elements of `Γ` that are linearly independent over `ℤ`. -/
noncomputable def rationalRank (V : ValuationSubring K) : Cardinal :=
  Module.rank ℚ (ℚ ⊗[ℤ] Additive V.ValueGroupˣ)

variable (k : Type*) [Field k] in
/-- The transcendence degree of the residue field of the valuation subring `V` over `k`, for `V` with the structure of a `k`-algebra. This is a cardinal. It is 0 if and only if the residue field is algebraic over `k` (`Singularity.residueTrdeg_eq_zero_iff`). -/
noncomputable def residueTrdeg (V : ValuationSubring K) [Algebra k V] : Cardinal :=
  Algebra.trdeg k (ResidueField V)

/-- The rational rank is the rank over `ℤ` of the value group in additive notation. The module `ℚ ⊗[ℤ] Γ` is the base change of `Γ` to `ℚ`, and a base change keeps the rank. -/
theorem rationalRank_eq_rank_int (V : ValuationSubring K) :
    rationalRank V = Module.rank ℤ (Additive V.ValueGroupˣ) :=
  (TensorProduct.isBaseChange ℤ (Additive V.ValueGroupˣ) ℚ).rank_eq

variable {k : Type*} [Field k]

/-- The residue field is algebraic over `k` if and only if its transcendence degree over `k` is 0. -/
theorem residueTrdeg_eq_zero_iff (V : ValuationSubring K) [Algebra k V] :
    residueTrdeg k V = 0 ↔ Algebra.IsAlgebraic k (ResidueField V) :=
  trdeg_eq_zero_iff

/-- The Abhyankar predicate in the notation of this file: `V` is an Abhyankar valuation of `K/k` if and only if the rational rank plus the residue transcendence degree is the transcendence degree of `K` over `k`. -/
theorem isAbhyankarValuation_iff [Algebra k K] (V : ValuationSubring K) [Algebra k V] :
    IsAbhyankarValuation k V ↔ rationalRank V + residueTrdeg k V = Algebra.trdeg k K :=
  Iff.rfl

/-- If all values of the nonzero elements of `K` are 1, then the valuation subring `V` is a field. Each nonzero element of `V` has the value 1, so it is a unit of `V`. -/
theorem isField_of_subsingleton_units_valueGroup (V : ValuationSubring K)
    (h : Subsingleton V.ValueGroupˣ) : IsField V := by
  refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {a} ha => ?_⟩
  have hva : V.valuation (a : K) ≠ 0 := by
    rw [ne_eq, Valuation.zero_iff]
    exact fun h0 => ha (Subtype.ext h0)
  have h1 : V.valuation (a : K) = 1 := by
    simpa using congrArg Units.val (Subsingleton.elim (Units.mk0 _ hva) 1)
  exact ((V.valuation_eq_one_iff a).mpr h1).exists_right_inv

/-- **A valuation of rank 1 has a rational rank that is not 0.** If the rational rank is 0, then the value group has rank 0 over `ℤ`. It has no torsion, because it is totally ordered, so it is trivial. Then `V` is a field, and a field has dimension 0, not 1. -/
theorem rationalRank_ne_zero_of_ringKrullDim_eq_one (V : ValuationSubring K)
    (hV : ringKrullDim V = 1) : rationalRank V ≠ 0 := by
  intro h0
  rw [rationalRank_eq_rank_int, rank_zero_iff] at h0
  have h := ringKrullDim_eq_zero_of_isField (isField_of_subsingleton_units_valueGroup V h0)
  rw [hV] at h
  exact one_ne_zero h

/-- **The rational rank of a valuation of rank 1 is a natural number `r` with `1 ≤ r ≤ n`**, where `n = trdeg_k K`. The bound `r ≤ n` is the inequality of Abhyankar (`Singularity.abhyankar_inequality`). The bound `1 ≤ r` is `Singularity.rationalRank_ne_zero_of_ringKrullDim_eq_one`. -/
theorem exists_rationalRank_eq_of_ringKrullDim_eq_one {K : Type*} [Field K] [Algebra k K]
    {n : ℕ} (htr : Algebra.trdeg k K = n) (V : ValuationSubring K) [Algebra k V]
    [IsScalarTower k V K] (hV : ringKrullDim V = 1) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ n ∧ rationalRank V = r := by
  have hle : rationalRank V ≤ n := by
    have h := abhyankar_inequality V (k := k)
    rw [htr] at h
    exact le_self_add.trans h
  obtain ⟨r, hr⟩ := Cardinal.lt_aleph0.mp (hle.trans_lt Cardinal.natCast_lt_aleph0)
  refine ⟨r, Nat.one_le_iff_ne_zero.mpr fun h0 => ?_, ?_, hr⟩
  · exact rationalRank_ne_zero_of_ringKrullDim_eq_one V hV (by rw [hr, h0, Nat.cast_zero])
  · rw [hr] at hle
    exact_mod_cast hle

/-- **A valuation of the cell `(r, s)` is an Abhyankar valuation if and only if `s = 0`.** Let `trdeg_k K = r + s`, let the rational rank of `V` be `r`, and let the residue field of `V` be algebraic over `k`. Then `V` is an Abhyankar valuation if and only if the transcendence defect `s` is 0. -/
theorem isAbhyankarValuation_iff_of_cell {K : Type*} [Field K] [Algebra k K] {r s : ℕ}
    (htr : Algebra.trdeg k K = (r + s : ℕ)) (V : ValuationSubring K) [Algebra k V]
    (h0 : residueTrdeg k V = 0) (hr : rationalRank V = r) :
    IsAbhyankarValuation k V ↔ s = 0 := by
  rw [isAbhyankarValuation_iff, h0, hr, htr, add_zero, Nat.cast_inj]
  omega

end Invariants

section Statements

/-- Local uniformization in transcendence degree `n` over fields of characteristic `p`, for the valuations of rank 1: let `k` be a field with `CharP k p`, let `K` be a function field over `k` with `trdeg_k K = n`, and let `V` be a valuation of `K/k` with `dim V = 1`. Then `V` has local uniformization. -/
def LocalUniformizationRankOneInDim (p n : ℕ) : Prop :=
  ∀ (k K : Type u) [Field k] [CharP k p] [Field K] [Algebra k K], IsFunctionField k K →
    Algebra.trdeg k K = n → ∀ (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K],
      ringKrullDim V = 1 → HasLocalUniformization k V

/-- **The reduction to rank 1 in transcendence degree `n`** over fields of characteristic `p`: if local uniformization holds for the valuations of rank 1 in each transcendence degree `m ≤ n`, then it holds for all valuations in transcendence degree `n`.

This is a theorem of the literature (Novacoski and Spivakovsky [NS14]). Boxes B5 and A1 of the milestone S15 (#687) prove it from Volume 9, Proposition 3.43.8 of the handbook: see `Singularity.T6RankReduction.rankOneReductionInDim_holds`. That file imports this one, so the main theorem of this file still takes it as a named hypothesis. The file does not check that the exact hypotheses of [NS14] match this form. -/
def RankOneReductionInDim (p n : ℕ) : Prop :=
  (∀ m ≤ n, LocalUniformizationRankOneInDim.{u} p m) → LocalUniformizationInDim.{u} p n

/-- Local uniformization in transcendence degree `n` over fields of characteristic `p`, for the valuations of rank 1 with a residue field that is algebraic over `k`: let `k` be a field with `CharP k p`, let `K` be a function field over `k` with `trdeg_k K = n`, and let `V` be a valuation of `K/k` with `dim V = 1` and `trdeg_k κ_V = 0`. Then `V` has local uniformization. -/
def LocalUniformizationRankOneAlgebraicInDim (p n : ℕ) : Prop :=
  ∀ (k K : Type u) [Field k] [CharP k p] [Field K] [Algebra k K], IsFunctionField k K →
    Algebra.trdeg k K = n → ∀ (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K],
      ringKrullDim V = 1 → residueTrdeg k V = 0 → HasLocalUniformization k V

/-- **Local uniformization in the cell `(r, s)`** over fields of characteristic `p`: let `k` be a field with `CharP k p`, let `K` be a function field over `k` with `trdeg_k K = r + s`, and let `V` be a valuation of `K/k` of rank 1 (`dim V = 1`), with a residue field that is algebraic over `k` (`trdeg_k κ_V = 0`) and with rational rank `r`. Then `V` has local uniformization. The number `s` is the transcendence defect of `V`.

The cell `(0, s)` contains no valuation (`Singularity.localUniformizationCell_zero_left`). For `r ≥ 1` the cell is not empty in general, but this file does not prove it. -/
def LocalUniformizationCell (p r s : ℕ) : Prop :=
  ∀ (k K : Type u) [Field k] [CharP k p] [Field K] [Algebra k K], IsFunctionField k K →
    Algebra.trdeg k K = (r + s : ℕ) →
      ∀ (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K],
        ringKrullDim V = 1 → residueTrdeg k V = 0 → rationalRank V = r →
          HasLocalUniformization k V

/-- **The Abhyankar cell `(n, 0)`**: local uniformization for the valuations of rank 1 of a function field of transcendence degree `n` with an algebraic residue field and rational rank `n`. These are Abhyankar valuations (`Singularity.isAbhyankarValuation_iff_of_cell`). The theorem of Knaf and Kuhlmann [KK05] gives this cell when the residue field is separable over `k`, but the cell asks for each field `k` of characteristic `p`. -/
def LocalUniformizationAbhyankarCell (p n : ℕ) : Prop :=
  LocalUniformizationCell.{u} p n 0

/-- **The cell `(r, 1)` of transcendence defect 1**: local uniformization for the valuations of rank 1 of a function field of transcendence degree `r + 1` with an algebraic residue field and rational rank `r`. For `r = 3` this is open in positive characteristic. -/
def LocalUniformizationDefectOneCell (p r : ℕ) : Prop :=
  LocalUniformizationCell.{u} p r 1

end Statements

section Sanity

variable {p n r s : ℕ}

/-- **The cell `(0, s)` is empty**, so its statement is true. A valuation of rank 1 has a rational rank that is not 0 (`Singularity.rationalRank_ne_zero_of_ringKrullDim_eq_one`). This is why the main theorem asks only for the cells with `r ≥ 1`. -/
theorem localUniformizationCell_zero_left : LocalUniformizationCell.{u} p 0 s := by
  intro k K _ _ _ _ _ _ V _ _ hV _ hr
  exact absurd (by rw [hr, Nat.cast_zero]) (rationalRank_ne_zero_of_ringKrullDim_eq_one V hV)

/-- **Local uniformization in transcendence degree `r + s` gives the cell `(r, s)`.** The cell is the restriction of `LocalUniformizationInDim p (r + s)` to a class of valuations. -/
theorem localUniformizationCell_of_localUniformizationInDim
    (h : LocalUniformizationInDim.{u} p (r + s)) : LocalUniformizationCell.{u} p r s :=
  fun k K _ _ _ _ hK htr V _ _ _ _ _ => h k K hK htr V

/-- **Local uniformization in transcendence degree `n` gives it for the valuations of rank 1.** -/
theorem LocalUniformizationRankOneInDim.of_localUniformizationInDim
    (h : LocalUniformizationInDim.{u} p n) : LocalUniformizationRankOneInDim.{u} p n :=
  fun k K _ _ _ _ hK htr V _ _ _ => h k K hK htr V

/-- **The cells of transcendence degree `n` are the valuations of rank 1 with an algebraic residue field.** Local uniformization holds for the valuations of rank 1 with an algebraic residue field in transcendence degree `n` if and only if it holds in each cell `(r, s)` with `r + s = n` and `1 ≤ r`. A valuation of rank 1 has a rational rank `r` with `1 ≤ r ≤ n` (`Singularity.exists_rationalRank_eq_of_ringKrullDim_eq_one`), so it lies in the cell `(r, n - r)`. -/
theorem localUniformizationRankOneAlgebraicInDim_iff_cells :
    LocalUniformizationRankOneAlgebraicInDim.{u} p n ↔
      ∀ r s : ℕ, r + s = n → 1 ≤ r → LocalUniformizationCell.{u} p r s := by
  constructor
  · rintro h r s rfl - k K _ _ _ _ hK htr V _ _ hV h0 -
    exact h k K hK htr V hV h0
  · intro h k K _ _ _ _ hK htr V _ _ hV h0
    obtain ⟨r, hr1, hrn, hr⟩ := exists_rationalRank_eq_of_ringKrullDim_eq_one htr V hV
    refine h r (n - r) (Nat.add_sub_cancel' hrn) hr1 k K hK ?_ V hV h0 hr
    rw [Nat.add_sub_cancel' hrn]
    exact htr

end Sanity

section Main

variable {p n : ℕ}

/-- **A valuation with a residue field that is not algebraic.** Assume local uniformization in each transcendence degree `m < n` over fields of characteristic `p`. Let `K/k` be a function field with `trdeg_k K = n`, and let `V` be a valuation of `K/k` with `trdeg_k κ_V ≠ 0`. Then `V` has local uniformization. This is the reduction `Singularity.hasLocalUniformization_of_trdeg_le_trdeg_residueField_add` with `d = n - 1`. -/
theorem hasLocalUniformization_of_residueTrdeg_ne_zero
    (H : ∀ m < n, LocalUniformizationInDim.{u} p m) {k K : Type u} [Field k] [CharP k p]
    [Field K] [Algebra k K] (hK : IsFunctionField k K) (htr : Algebra.trdeg k K = n)
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K] (h0 : residueTrdeg k V ≠ 0) :
    HasLocalUniformization k V := by
  have h1 : 1 ≤ Algebra.trdeg k (ResidueField V) := Cardinal.one_le_iff_ne_zero.mpr h0
  have hn : 1 ≤ n := by
    have := h1.trans ((trdeg_residueField_le_trdeg V).trans htr.le)
    exact_mod_cast this
  refine hasLocalUniformization_of_trdeg_le_trdeg_residueField_add (d := n - 1)
    (fun m hm => H m (by omega)) hK V ?_
  have hcast : (n : Cardinal) = 1 + ((n - 1 : ℕ) : Cardinal) := by
    exact_mod_cast (by omega : n = 1 + (n - 1))
  rw [htr, hcast]
  gcongr

/-- **Local uniformization in transcendence degree `n` from the cells, with named hypotheses.** Let `p` and `n` be natural numbers. Assume these statements.

* (a) `hred`: the reduction to rank 1 in transcendence degree `n` (`Singularity.RankOneReductionInDim`, a theorem of the literature that is not in Lean).
* (b) `hlow`: local uniformization in each transcendence degree `m < n` over fields of characteristic `p`. The proved reduction to an algebraic residue field (`Singularity.hasLocalUniformization_of_trdeg_le_trdeg_residueField_add`) uses it.
* (c) `hcell`: local uniformization in each cell `(r, s)` with `r + s = n` and `1 ≤ r`.

Then local uniformization holds in transcendence degree `n` over fields of characteristic `p`. The theorem proves only the case split. It does not prove any of the hypotheses. -/
theorem localUniformizationInDim_of_cells (hred : RankOneReductionInDim.{u} p n)
    (hlow : ∀ m < n, LocalUniformizationInDim.{u} p m)
    (hcell : ∀ r s : ℕ, r + s = n → 1 ≤ r → LocalUniformizationCell.{u} p r s) :
    LocalUniformizationInDim.{u} p n := by
  refine hred fun m hm => ?_
  rcases hm.lt_or_eq with hm | rfl
  · exact .of_localUniformizationInDim (hlow m hm)
  intro k K _ _ _ _ hK htr V _ _ hV
  by_cases h0 : residueTrdeg k V = 0
  · exact localUniformizationRankOneAlgebraicInDim_iff_cells.mpr hcell k K hK htr V hV h0
  · exact hasLocalUniformization_of_residueTrdeg_ne_zero hlow hK htr V h0

/-- **Local uniformization in dimension 4 from the four cells, with named hypotheses.** Assume, for each prime `p`, the reduction to rank 1 in transcendence degree 4, and local uniformization in the four cells of dimension 4 over fields of characteristic `p`:

* `h40`: the Abhyankar cell `(4, 0)`;
* `h31`: the cell `(3, 1)` of transcendence defect 1;
* `h22`: the cell `(2, 2)`;
* `h13`: the cell `(1, 3)`.

Assume also the theorem of Lipman in transcendence degree 2 (`LocalUniformizationTrdegTwo`) and the theorem of Cossart and Piltant in transcendence degree 3 (`localUniformization_three`). Then `LocalUniformizationFour` holds. The cells `(3, 1)`, `(2, 2)` and `(1, 3)` are open problems in positive characteristic. This theorem does not prove local uniformization in dimension 4. -/
theorem localUniformizationFour_of_cells
    (hred : ∀ p : ℕ, p.Prime → RankOneReductionInDim.{u} p 4)
    (htwo : LocalUniformizationTrdegTwo.{u}) (hthree : localUniformization_three.{u})
    (h40 : ∀ p : ℕ, p.Prime → LocalUniformizationAbhyankarCell.{u} p 4)
    (h31 : ∀ p : ℕ, p.Prime → LocalUniformizationDefectOneCell.{u} p 3)
    (h22 : ∀ p : ℕ, p.Prime → LocalUniformizationCell.{u} p 2 2)
    (h13 : ∀ p : ℕ, p.Prime → LocalUniformizationCell.{u} p 1 3) :
    LocalUniformizationFour.{u} := by
  intro p hp
  refine localUniformizationInDim_of_cells (hred p hp) (fun m hm => ?_) fun r s hrs hr => ?_
  · interval_cases m
    · exact localUniformizationInDim_zero p
    · exact localUniformizationInDim_one p
    · intro k K _ _ _ _ hK htr V _ _
      exact htwo k K hK htr V
    · exact hthree p hp
  · obtain rfl : s = 4 - r := by omega
    have hr4 : r ≤ 4 := by omega
    interval_cases r
    · exact h13 p hp
    · exact h22 p hp
    · exact h31 p hp
    · exact h40 p hp

end Main

end Singularity
