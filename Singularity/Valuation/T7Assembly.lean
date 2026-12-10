/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T7ClassClosure
import Singularity.Valuation.T6AbhyankarCell
import Singularity.Valuation.T6PerfectCell

/-!
# The cells of Target T7 and the assembly

This file is Level 0 and box A3 of the Lean work on Target T7 (milestone S14, issue #685). Target T7 is one purely inseparable step `z ^ p = a` along a valuation of rank 1 with residue field `k`. Its Lean statement is `Singularity.LocalUniformizationPthRootStep p n` in `Singularity/Threefold/InseparableStep/PurelyInseparableStepStatement.lean`.

The file states Target T7 in each of the five cells of the handbook (Volume 9, Definition 11.1.4), proves that the five cell statements together give Target T7, and puts the known cells and the open cells into one structure `Singularity.T7Hypotheses`. It also proves the known cells from the results on main and from the cited theorems (box A3).

## The cells

Let `(K, V)` be a pair of Target T7: `K/k` is a function field of transcendence degree `n`, and `V` has rank 1 and residue field `k`. Let `r` be the rational rank of the value group of `V` and let `s = n - r` be the transcendence defect (Volume 9, Definition 11.1.1). The pair lies in

1. the cell 1 if `n ≤ 3`;
2. the cell 2 if `n ≥ 4` and `s = 0`;
3. the cell 3 if `n ≥ 4`, `s = 1` and the value group is finitely generated;
4. the cell 4 if `n ≥ 4`, `s = 1` and the value group is not finitely generated;
5. the cell 5 if `n ≥ 4` and `s ≥ 2`.

## Main definitions

* `Singularity.LocalUniformizationPthRootStepOn p n C`: the statement of Target T7 for the pairs `(K, V)` with the property `C K V`.
* `Singularity.LocalUniformizationPthRootStepCellOne` to `Singularity.LocalUniformizationPthRootStepCellFive`: the statement of Target T7 in the cells 1 to 5.
* `Singularity.T7Hypotheses p n`: the cited and the open inputs of Target T7. The fields are the theorem of Lipman for `n = 2`, the theorem of Cossart and Piltant for `n = 3` (both cited), and Target T7 in the cells 4 and 5 (both open). The cells 2 and 3 are not fields, because they are proved.

## Main results

* `Singularity.T7Assembly.localUniformizationPthRootStep_of_cells`: **the cell split (Level 0).** The five cell statements give Target T7.
* `Singularity.T7Assembly.localUniformizationPthRootStep_iff_cells`: Target T7 is the five cell statements together.
* `Singularity.T7Assembly.localUniformizationPthRootStepCellOne_of_cited`: Target T7 in the cell 1, from the theorems of Lipman and of Cossart and Piltant (A3).
* `Singularity.T7Assembly.localUniformizationPthRootStepCellTwo_of_localUniformization_abhyankar`: Target T7 in the cell 2, from the theorem of Knaf and Kuhlmann (A3).
* `Singularity.T7Assembly.localUniformizationPthRootStepCellTwo_holds`: Target T7 in the cell 2, with no hypothesis. It uses Volume 9, Theorem 13.7.5 in place of the theorem of Knaf and Kuhlmann.
* `Singularity.T7Assembly.localUniformizationPthRootStepCellThree_holds`: Target T7 in the cell 3, with no hypothesis. This is A1.
* `Singularity.T7Assembly.localUniformizationPthRootStepCellFour_of_notFinitelyGenerated`: Target T7 in the cell 4, from the kernel K2. K2 is proved in Lean, and the cell 4 is `Singularity.T3KernelTwo.localUniformizationPthRootStepCellFour_holds`.
* `Singularity.T7Assembly.localUniformizationPthRootStepCellFive_of_cells`: Target T7 in the cell 5, from the open cells `(r, s)` with `s ≥ 2`.
* `Singularity.T7Assembly.localUniformizationPthRootStep_of_t7Hypotheses`: **Target T7 from `T7Hypotheses`.**
* `Singularity.T7Assembly.localUniformizationPthRootStep_of_four_le`: for `n ≥ 4`, Target T7 from the open cells 4 and 5 only.

## The proof

Let `(K, V)` be a pair of Target T7. The rational rank `r` of `V` is a natural number with `1 ≤ r ≤ n` (`Singularity.exists_rationalRank_eq_of_ringKrullDim_eq_one`, from the inequality of Abhyankar). So `s = n - r` is a natural number, and exactly one of the five conditions holds. This gives the cell split.

For a known cell, let `L = K(z)` with `z ^ p = a`, and let `W` be the valuation subring of `L` over `V`. The results of `Singularity/Valuation/T7ClassClosure.lean` show that `L` is a function field of transcendence degree `n` and that `W` has rank 1, residue field `k` and the rational rank of `V` (Volume 9, Lemma 2.8.2 and Proposition 2.8.4). So `(L, W)` lies in the cell of `(K, V)`, and it is enough to know local uniformization for all pairs of the cell (Volume 9, Theorem 11.1.8, part 2). The hypothesis that `V` has local uniformization is not used.

* In the cell 1, local uniformization holds in each transcendence degree less than 4 (`Singularity.localUniformizationInDim_lt_four`). The degrees 0 and 1 are proved. The degrees 2 and 3 are the cited theorems.
* In the cell 2, `W` is an Abhyankar valuation. Volume 9, Theorem 13.7.5 (`Singularity.localUniformizationCellAlgClosed_abhyankar_holds`) gives local uniformization of `W` over the algebraically closed field `k`, with no hypothesis. The theorem of Knaf and Kuhlmann gives it too (`Singularity.hasLocalUniformization_of_cell_of_perfectField`).
* In the cell 3, Target T1 gives local uniformization of `W`. This is A1 (`Singularity.T7ClassClosure.localUniformizationPthRootStepFinitelyGenerated_holds`).
* In the cell 4, the value group of `V` is the value group of the restriction of `W` to `K`, so it is a subgroup of the value group of `W`. If the value group of `W` is finitely generated, then the value group of `V` is finitely generated. So `(L, W)` is again in the cell 4, and the kernel K2 applies to it.

## The choices

The rational rank is the cardinal `Singularity.rationalRank V`, as in `Singularity.LocalUniformizationCell`. The cells use no subtraction. Since `r ≤ n`, the condition `s = 0` is `r = n`, the condition `s = 1` is `r + 1 = n`, and the condition `s ≥ 2` is `r + 2 ≤ n`. These are equations and inequalities of cardinals. The value group is finitely generated if `Module.Finite ℤ (Additive V.ValueGroupˣ)`, as in `Singularity.LocalUniformizationPthRootStepFinitelyGenerated`.

Each cell statement is `Singularity.LocalUniformizationPthRootStep p n` with one more hypothesis: the condition of the cell. So each cell statement is the restriction of Target T7 to the pairs of the cell, and Target T7 gives each cell statement. The conditions on `n` (`n ≤ 3` and `n ≥ 4`) are part of the hypothesis of the cell, as in Definition 11.1.4.

The plan of #685 asks for the theorem of Knaf and Kuhlmann as a field of `T7Hypotheses` for the cell 2. On main the cell 2 has a proof with no hypothesis, by Theorem 13.7.5 (box A3 of #687). So the cell 2 is not a field. The form with the theorem of Knaf and Kuhlmann is the theorem `localUniformizationPthRootStepCellTwo_of_localUniformization_abhyankar`. The library proves that theorem (`Singularity.localUniformization_abhyankar_holds`), so this form has no hypothesis either.

## What is not proved

* This file does not prove Target T7 in the cell 4 or in the cell 5. The cell 4 follows from the kernel K2, and K2 is proved in Lean (`Singularity.T3KernelTwo.localUniformizationDefectOneNotFinitelyGenerated_holds`). So the field `cellFour` of `T7Hypotheses` is proved (`Singularity.T3KernelTwo.localUniformizationPthRootStepCellFour_holds`). This is a result of this project, and no reader outside the project has checked it. The field `cellFive` is open. The tame part of the cell 4 is Target T2, which is proved in Lean for a prime `p` (`Singularity.T2Proof.localUniformizationTameCorankOne_holds`). The file does not show that the tame condition passes to `(L, W)`, so it does not use Target T2. The cell 5 is open in dimension 4 and more.
* The theorems of Lipman and of Cossart and Piltant are cited. They are not proved in Lean.
* Target T7 for `n = 1` with no hypothesis (box A2) is not stated here as a separate theorem.
* The file does not prove the form T7`^rc` of Target T7 with one regular center (Volume 9, Definition 11.1.3), and it does not prove that Target T7 in a cell gives local uniformization in the cell (Volume 9, Remark 11.1.9).

## References

* The handbook, Volume 9, Section 11.1 (Definitions 11.1.1 and 11.1.4, Theorem 11.1.8), Section 11.2 (Corollary 11.2.7), Section 11.7 (the known cells) and Section 11.9 (the cells that stay open).
* [Abh56s] S. S. Abhyankar, *Local uniformization on algebraic surfaces over ground fields of characteristic p ≠ 0*, Ann. of Math. 63 (1956).
* [CP08] V. Cossart and O. Piltant, *Resolution of singularities of threefolds in positive characteristic I*, J. Algebra 320 (2008).
* [CP09] V. Cossart and O. Piltant, *Resolution of singularities of threefolds in positive characteristic II*, J. Algebra 321 (2009).
* [KK05] H. Knaf and F.-V. Kuhlmann, *Abhyankar places admit local uniformization in any characteristic*, Ann. Sci. École Norm. Sup. 38 (2005).
-/

open IsLocalRing

universe u

namespace Singularity

section Statements

/-- **The statement of Target T7 on a class of pairs.** Let `C` be a property of the pairs `(K, V)` of a field `K` and a valuation subring `V` of `K`. The statement is `Singularity.LocalUniformizationPthRootStep p n` for the pairs `(K, V)` with `C K V`. This is a definition of a proposition, not an axiom. -/
def LocalUniformizationPthRootStepOn (p n : ℕ)
    (C : ∀ (K : Type u) [Field K], ValuationSubring K → Prop) : Prop :=
  ∀ (k K : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K],
    IsFunctionField k K → Algebra.trdeg k K = n →
      ∀ (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K],
        ringKrullDim V = 1 → Function.Surjective (algebraMap k (ResidueField V)) → C K V →
          HasLocalUniformization k V → ∀ a : K, (∀ b : K, b ^ p ≠ a) →
            ∀ (L : Type u) [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L] (z : L),
              z ^ p = algebraMap K L a → Algebra.adjoin K {z} = ⊤ →
                ∀ W : ValuationSubring L, W.comap (algebraMap K L) = V →
                  HasLocalUniformization k W

/-- **The statement of Target T7 in the cell 1** (Volume 9, Definition 11.1.4): the statement `Singularity.LocalUniformizationPthRootStep p n` when `n ≤ 3`. This is a definition of a proposition, not an axiom. It follows from the cited theorems of Lipman and of Cossart and Piltant (`Singularity.T7Assembly.localUniformizationPthRootStepCellOne_of_cited`). -/
def LocalUniformizationPthRootStepCellOne (p n : ℕ) : Prop :=
  LocalUniformizationPthRootStepOn.{u} p n fun (K : Type u) [Field K] (_ : ValuationSubring K) =>
    n ≤ 3

/-- **The statement of Target T7 in the cell 2** (Volume 9, Definition 11.1.4): the statement `Singularity.LocalUniformizationPthRootStep p n` when `n ≥ 4` and the transcendence defect is 0, that is the rational rank of `V` is `n`. This is a definition of a proposition, not an axiom. It is proved for a prime `p` (`Singularity.T7Assembly.localUniformizationPthRootStepCellTwo_holds`). -/
def LocalUniformizationPthRootStepCellTwo (p n : ℕ) : Prop :=
  LocalUniformizationPthRootStepOn.{u} p n fun (K : Type u) [Field K] (V : ValuationSubring K) =>
    4 ≤ n ∧ rationalRank V = n

/-- **The statement of Target T7 in the cell 3** (Volume 9, Definition 11.1.4): the statement `Singularity.LocalUniformizationPthRootStep p n` when `n ≥ 4`, the transcendence defect is 1, that is `r + 1 = n` for the rational rank `r` of `V`, and the value group of `V` is finitely generated. This is a definition of a proposition, not an axiom. It is proved for a prime `p` (`Singularity.T7Assembly.localUniformizationPthRootStepCellThree_holds`). -/
def LocalUniformizationPthRootStepCellThree (p n : ℕ) : Prop :=
  LocalUniformizationPthRootStepOn.{u} p n fun (K : Type u) [Field K] (V : ValuationSubring K) =>
    4 ≤ n ∧ rationalRank V + 1 = n ∧ Module.Finite ℤ (Additive V.ValueGroupˣ)

/-- **The statement of Target T7 in the cell 4** (Volume 9, Definition 11.1.4): the statement `Singularity.LocalUniformizationPthRootStep p n` when `n ≥ 4`, the transcendence defect is 1, that is `r + 1 = n` for the rational rank `r` of `V`, and the value group of `V` is not finitely generated. This is a definition of a proposition, not an axiom. The kernel K2 gives it (`Singularity.T7Assembly.localUniformizationPthRootStepCellFour_of_notFinitelyGenerated`). It is proved in Lean for a prime `p` (`Singularity.T3KernelTwo.localUniformizationPthRootStepCellFour_holds`). -/
def LocalUniformizationPthRootStepCellFour (p n : ℕ) : Prop :=
  LocalUniformizationPthRootStepOn.{u} p n fun (K : Type u) [Field K] (V : ValuationSubring K) =>
    4 ≤ n ∧ rationalRank V + 1 = n ∧ ¬ Module.Finite ℤ (Additive V.ValueGroupˣ)

/-- **The statement of Target T7 in the cell 5** (Volume 9, Definition 11.1.4): the statement `Singularity.LocalUniformizationPthRootStep p n` when `n ≥ 4` and the transcendence defect is at least 2, that is `r + 2 ≤ n` for the rational rank `r` of `V`. This is a definition of a proposition, not an axiom. It is open. The cells `(r, s)` with `s ≥ 2` give it (`Singularity.T7Assembly.localUniformizationPthRootStepCellFive_of_cells`). -/
def LocalUniformizationPthRootStepCellFive (p n : ℕ) : Prop :=
  LocalUniformizationPthRootStepOn.{u} p n fun (K : Type u) [Field K] (V : ValuationSubring K) =>
    4 ≤ n ∧ rationalRank V + 2 ≤ n

/-- **The inputs of Target T7 that are not proved in Lean.** The fields `trdegTwo` and `three` are cited theorems: local uniformization in transcendence degree 2 (Abhyankar [Abh56s], in the form of Volume 5, Proposition 3.1.2) and in transcendence degree 3 (Cossart and Piltant [CP08], [CP09]). They give the cell 1. The fields `cellFour` and `cellFive` are Target T7 in the cells 4 and 5. The field `cellFive` is open. The field `cellFour` is proved in Lean (`Singularity.T3KernelTwo.localUniformizationPthRootStepCellFour_holds`), and `Singularity.T3KernelTwo.t7Hypotheses_of_cellFive` builds the structure without it. The cells 2 and 3 are not fields, because they are proved (`Singularity.T7Assembly.localUniformizationPthRootStepCellTwo_holds`, `Singularity.T7Assembly.localUniformizationPthRootStepCellThree_holds`). So the structure is not proved. -/
structure T7Hypotheses (p n : ℕ) : Prop where
  /-- Local uniformization in transcendence degree 2 over each field (cited, Volume 5, Proposition 3.1.2). -/
  trdegTwo : LocalUniformizationTrdegTwo.{u}
  /-- Local uniformization in transcendence degree 3, the theorem of Cossart and Piltant (cited). -/
  three : localUniformization_three.{u}
  /-- Target T7 in the cell 4 (proved in Lean, `Singularity.T3KernelTwo.localUniformizationPthRootStepCellFour_holds`). -/
  cellFour : LocalUniformizationPthRootStepCellFour.{u} p n
  /-- Target T7 in the cell 5 (open). -/
  cellFive : LocalUniformizationPthRootStepCellFive.{u} p n

end Statements

namespace T7Assembly

variable {p n : ℕ}

section Split

/-- **Target T7 gives Target T7 on each class.** The statement on a class has one more hypothesis. -/
theorem localUniformizationPthRootStepOn_of_pthRootStep
    (h : LocalUniformizationPthRootStep.{u} p n)
    (C : ∀ (K : Type u) [Field K], ValuationSubring K → Prop) :
    LocalUniformizationPthRootStepOn.{u} p n C := by
  intro k K _ _ _ _ _ hK htr V _ _ hV hres _ hLU a ha L _ _ _ _ z hz hL W hW
  exact h k K hK htr V hV hres hLU a ha L z hz hL W hW

/-- **The cell split (Level 0 of #685).** The statements of Target T7 in the cells 1 to 5 give the statement of Target T7. Each pair `(K, V)` of Target T7 lies in one of the five cells, because the rational rank `r` of `V` is a natural number with `r ≤ n` (`Singularity.exists_rationalRank_eq_of_ringKrullDim_eq_one`). The theorem does not prove a cell. -/
theorem localUniformizationPthRootStep_of_cells
    (h1 : LocalUniformizationPthRootStepCellOne.{u} p n)
    (h2 : LocalUniformizationPthRootStepCellTwo.{u} p n)
    (h3 : LocalUniformizationPthRootStepCellThree.{u} p n)
    (h4 : LocalUniformizationPthRootStepCellFour.{u} p n)
    (h5 : LocalUniformizationPthRootStepCellFive.{u} p n) :
    LocalUniformizationPthRootStep.{u} p n := by
  intro k K _ _ _ _ _ hK htr V _ _ hV hres hLU a ha L _ _ _ _ z hz hL W hW
  obtain ⟨r, -, hrn, hr⟩ := exists_rationalRank_eq_of_ringKrullDim_eq_one htr V hV
  by_cases hn : n ≤ 3
  · exact h1 k K hK htr V hV hres hn hLU a ha L z hz hL W hW
  have hn4 : 4 ≤ n := by omega
  by_cases hs0 : r = n
  · exact h2 k K hK htr V hV hres ⟨hn4, by rw [hr, hs0]⟩ hLU a ha L z hz hL W hW
  by_cases hs1 : r + 1 = n
  · have hc : rationalRank V + 1 = n := by rw [hr, ← hs1, Nat.cast_add, Nat.cast_one]
    by_cases hfg : Module.Finite ℤ (Additive V.ValueGroupˣ)
    · exact h3 k K hK htr V hV hres ⟨hn4, hc, hfg⟩ hLU a ha L z hz hL W hW
    · exact h4 k K hK htr V hV hres ⟨hn4, hc, hfg⟩ hLU a ha L z hz hL W hW
  · have hc : rationalRank V + 2 ≤ n := by
      rw [hr]
      exact_mod_cast (by omega : r + 2 ≤ n)
    exact h5 k K hK htr V hV hres ⟨hn4, hc⟩ hLU a ha L z hz hL W hW

/-- **Target T7 is the five cell statements.** The statement of Target T7 holds if and only if the statements in the cells 1 to 5 hold. The theorem does not prove a cell. -/
theorem localUniformizationPthRootStep_iff_cells :
    LocalUniformizationPthRootStep.{u} p n ↔
      LocalUniformizationPthRootStepCellOne.{u} p n ∧
        LocalUniformizationPthRootStepCellTwo.{u} p n ∧
          LocalUniformizationPthRootStepCellThree.{u} p n ∧
            LocalUniformizationPthRootStepCellFour.{u} p n ∧
              LocalUniformizationPthRootStepCellFive.{u} p n :=
  ⟨fun h => ⟨localUniformizationPthRootStepOn_of_pthRootStep h _,
    localUniformizationPthRootStepOn_of_pthRootStep h _,
    localUniformizationPthRootStepOn_of_pthRootStep h _,
    localUniformizationPthRootStepOn_of_pthRootStep h _,
    localUniformizationPthRootStepOn_of_pthRootStep h _⟩,
    fun h => localUniformizationPthRootStep_of_cells h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2⟩

end Split

section Step

/-- **The pair after the step lies in the cell of the pair before it** (Volume 9, Corollary 11.2.7). Let `L = K(z)` with `z ^ p = a`, and let `W` be the valuation subring of `L` over `V`. Assume that each structure of a `k`-algebra on `W` that is compatible with `L` gives local uniformization of `W`, when `L` is a function field of transcendence degree `n`, `W` has rank 1, residue field `k` and the rational rank of `V`, and a finitely generated value group of `W` gives a finitely generated value group of `V`. Then `W` has local uniformization. The facts on `(L, W)` are from `Singularity/Valuation/T7ClassClosure.lean`. -/
theorem hasLocalUniformization_of_step [hp : Fact p.Prime] {k K L : Type u} [Field k]
    [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K] [Field L] [Algebra K L] [Algebra k L]
    [IsScalarTower k K L] (hK : IsFunctionField k K) (htr : Algebra.trdeg k K = n)
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K] (hV : ringKrullDim V = 1)
    (hres : Function.Surjective (algebraMap k (ResidueField V))) {a : K} {z : L}
    (hz : z ^ p = algebraMap K L a) (hL : Algebra.adjoin K {z} = ⊤) (W : ValuationSubring L)
    (hW : W.comap (algebraMap K L) = V)
    (H : ∀ [Algebra k W] [IsScalarTower k W L], IsFunctionField k L → Algebra.trdeg k L = n →
      ringKrullDim W = 1 → Function.Surjective (algebraMap k (ResidueField W)) →
        rationalRank W = rationalRank V →
          (Module.Finite ℤ (Additive W.ValueGroupˣ) → Module.Finite ℤ (Additive V.ValueGroupˣ)) →
            HasLocalUniformization k W) :
    HasLocalUniformization k W := by
  have : ExpChar k p := ExpChar.prime hp.out
  have : ExpChar K p := expChar_of_injective_algebraMap (algebraMap k K).injective p
  have : ExpChar L p := expChar_of_injective_algebraMap (algebraMap k L).injective p
  have : FiniteDimensional K L :=
    T7ClassClosure.finiteDimensional_of_adjoin_eq_top hp.out.ne_zero hz hL
  have hq := T7ClassClosure.pow_mem_fieldRange_of_adjoin_eq_top hz hL
  have hkW : ∀ c : k, algebraMap k L c ∈ W := by
    intro c
    rw [IsScalarTower.algebraMap_apply k K L, ← ValuationSubring.mem_comap, hW,
      IsScalarTower.algebraMap_apply k V K]
    exact (algebraMap k V c).2
  let : Algebra k W := ((algebraMap k L).codRestrict W hkW).toAlgebra
  have : IsScalarTower k W L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact H (T7ClassClosure.isFunctionField_of_finiteDimensional hK)
    ((trdeg_eq_of_finiteDimensional (K := K)).trans htr)
    ((T7ClassClosure.ringKrullDim_eq_of_pow_mem hq hW).trans hV)
    (T7ClassClosure.surjective_algebraMap_residueField_of_pow_mem hq hW hres)
    (T7ClassClosure.rationalRank_eq_of_pow_mem hq hW)
    (fun hfg => hW ▸ T7ClassClosure.module_finite_valueGroup_comap _ W hfg)

end Step

section Cells

/-- **Target T7 in the cell 1, from the cited theorems (A3).** Let `p` be a prime. The theorem of Lipman in transcendence degree 2 (`Singularity.LocalUniformizationTrdegTwo`, cited) and the theorem of Cossart and Piltant in transcendence degree 3 (`Singularity.localUniformization_three`, cited) give Target T7 in the cell 1 (Volume 9, Theorem 11.7.3 and Proposition 11.7.2). The degrees 0 and 1 need no citation. -/
theorem localUniformizationPthRootStepCellOne_of_cited (hp : p.Prime)
    (htwo : LocalUniformizationTrdegTwo.{u}) (hthree : localUniformization_three.{u}) :
    LocalUniformizationPthRootStepCellOne.{u} p n := by
  have : Fact p.Prime := ⟨hp⟩
  intro k K _ _ _ _ _ hK htr V _ _ hV hres hn _ a _ L _ _ _ _ z hz hL W hW
  have hn : n ≤ 3 := hn
  exact hasLocalUniformization_of_step hK htr V hV hres hz hL W hW fun hL' htrL _ _ _ _ =>
    localUniformizationInDim_lt_four p hp htwo hthree n (by omega) k L hL' htrL W

/-- **Target T7 in the cell 2, from the theorem of Knaf and Kuhlmann (A3).** Let `p` be a prime. The theorem of Knaf and Kuhlmann [KK05, Theorem 1.1] (`Singularity.localUniformization_abhyankar`, proved as `Singularity.localUniformization_abhyankar_holds`) gives Target T7 in the cell 2 (Volume 9, Theorem 11.7.4). After the step, `W` has the rational rank `n` and residue field `k`, so it is an Abhyankar valuation. The theorem `localUniformizationPthRootStepCellTwo_holds` gives the same statement with no hypothesis. -/
theorem localUniformizationPthRootStepCellTwo_of_localUniformization_abhyankar [Fact p.Prime] :
    LocalUniformizationPthRootStepCellTwo.{u} p n := by
  intro k K _ _ _ _ _ hK htr V _ _ hV hres hc _ a _ L _ _ _ _ z hz hL W hW
  exact hasLocalUniformization_of_step hK htr V hV hres hz hL W hW fun hL' htrL _ hresW hrW _ =>
    hasLocalUniformization_of_cell_of_perfectField hL' htrL W
      (residueTrdeg_eq_zero_of_surjective W hresW) (hrW.trans hc.2)

/-- **Target T7 in the cell 2, with no hypothesis.** For a prime `p` and each `n`, Target T7 holds in the cell 2. After the step, `W` lies in the cell `(n, 0)` over the algebraically closed field `k`. Volume 9, Theorem 13.7.5 (`Singularity.localUniformizationCellAlgClosed_abhyankar_holds`) gives local uniformization of `W` with no hypothesis. -/
theorem localUniformizationPthRootStepCellTwo_holds (p n : ℕ) [Fact p.Prime] :
    LocalUniformizationPthRootStepCellTwo.{u} p n := by
  intro k K _ _ _ _ _ hK htr V _ _ hV hres hc _ a _ L _ _ _ _ z hz hL W hW
  exact hasLocalUniformization_of_step hK htr V hV hres hz hL W hW fun hL' htrL hW1 hresW hrW _ =>
    localUniformizationCellAlgClosed_abhyankar_holds p n k L hL' (by simpa using htrL) W hW1
      (residueTrdeg_eq_zero_of_surjective W hresW) (hrW.trans hc.2)

/-- **The rational rank in the cells 3 and 4 is a natural number.** If `trdeg_k K = n` and `rationalRank V + 1 = n`, then `n = r + 1` and `rationalRank V = r` for some natural number `r`. -/
theorem exists_eq_add_one_of_rationalRank_add_one_eq {k K : Type u} [Field k] [Field K]
    [Algebra k K] (htr : Algebra.trdeg k K = n) (V : ValuationSubring K) [Algebra k V]
    [IsScalarTower k V K] (hV : ringKrullDim V = 1) (hc : rationalRank V + 1 = n) :
    ∃ r : ℕ, n = r + 1 ∧ rationalRank V = r := by
  obtain ⟨r, -, -, hr⟩ := exists_rationalRank_eq_of_ringKrullDim_eq_one htr V hV
  refine ⟨r, ?_, hr⟩
  have h : ((r + 1 : ℕ) : Cardinal) = n := by rw [Nat.cast_add, Nat.cast_one, ← hr, hc]
  exact_mod_cast h.symm

/-- **Target T7 in the cell 3, with no hypothesis (A1).** For a prime `p` and each `n`, Target T7 holds in the cell 3. This is `Singularity.T7ClassClosure.localUniformizationPthRootStepFinitelyGenerated_holds` for `r = n - 1`, from Target T1. -/
theorem localUniformizationPthRootStepCellThree_holds (p n : ℕ) [Fact p.Prime] :
    LocalUniformizationPthRootStepCellThree.{u} p n := by
  intro k K _ _ _ _ _ hK htr V _ _ hV hres hc hLU a ha L _ _ _ _ z hz hL W hW
  obtain ⟨-, hc, hfg⟩ := hc
  obtain ⟨r, rfl, hr⟩ := exists_eq_add_one_of_rationalRank_add_one_eq htr V hV hc
  exact T7ClassClosure.localUniformizationPthRootStepFinitelyGenerated_holds p r k K hK htr V hV
    hres hfg hr hLU a ha L z hz hL W hW

/-- **Target T7 in the cell 4, from the kernel K2.** Let `p` be a prime. The kernel K2 for `r = n - 1` (`Singularity.LocalUniformizationDefectOneNotFinitelyGenerated p (n - 1)`, Volume 9, Conjecture 2.7.11) gives Target T7 in the cell 4. After the step, the value group of `W` is not finitely generated, because the value group of `V` is a subgroup of it. For a prime `p` the kernel K2 is Target T3 (`Singularity.T0DefectOne.localUniformizationDefectOneNotFinitelyGenerated_iff_wild`). K2 is proved in Lean (`Singularity.T3KernelTwo.localUniformizationDefectOneNotFinitelyGenerated_holds`), and the cell 4 is `Singularity.T3KernelTwo.localUniformizationPthRootStepCellFour_holds`. -/
theorem localUniformizationPthRootStepCellFour_of_notFinitelyGenerated [Fact p.Prime]
    (h : LocalUniformizationDefectOneNotFinitelyGenerated.{u} p (n - 1)) :
    LocalUniformizationPthRootStepCellFour.{u} p n := by
  intro k K _ _ _ _ _ hK htr V _ _ hV hres hc _ a _ L _ _ _ _ z hz hL W hW
  obtain ⟨-, hc, hfg⟩ := hc
  obtain ⟨r, rfl, hr⟩ := exists_eq_add_one_of_rationalRank_add_one_eq htr V hV hc
  rw [Nat.add_sub_cancel] at h
  exact hasLocalUniformization_of_step hK htr V hV hres hz hL W hW
    fun hL' htrL hW1 hresW hrW hfgW =>
      h k L hL' htrL W hW1 (residueTrdeg_eq_zero_of_surjective W hresW) (hrW.trans hr)
        (fun hW' => hfg (hfgW hW'))

/-- **Target T7 in the cell 5, from the cells `(r, s)` with `s ≥ 2`.** Let `p` be a prime. Local uniformization in each cell `(r, s)` with `r + s = n` and `s ≥ 2` over the algebraically closed fields of characteristic `p` (`Singularity.LocalUniformizationCellAlgClosed p r s`, open for `n ≥ 4`) gives Target T7 in the cell 5. After the step, `W` lies in the cell `(r, s)` of `V`. -/
theorem localUniformizationPthRootStepCellFive_of_cells [Fact p.Prime]
    (h : ∀ r s : ℕ, r + s = n → 2 ≤ s → LocalUniformizationCellAlgClosed.{u} p r s) :
    LocalUniformizationPthRootStepCellFive.{u} p n := by
  intro k K _ _ _ _ _ hK htr V _ _ hV hres hc _ a _ L _ _ _ _ z hz hL W hW
  obtain ⟨-, hc⟩ := hc
  obtain ⟨r, -, hrn, hr⟩ := exists_rationalRank_eq_of_ringKrullDim_eq_one htr V hV
  have hr2 : r + 2 ≤ n := by
    rw [hr] at hc
    exact_mod_cast hc
  exact hasLocalUniformization_of_step hK htr V hV hres hz hL W hW
    fun hL' htrL hW1 hresW hrW _ =>
      h r (n - r) (by omega) (by omega) k L hL' (by rwa [Nat.add_sub_cancel' hrn]) W hW1
        (residueTrdeg_eq_zero_of_surjective W hresW) (hrW.trans hr)

end Cells

section Main

/-- **Target T7 from `T7Hypotheses`.** Let `p` be a prime. The cited theorems of Lipman and of Cossart and Piltant and the open statements of Target T7 in the cells 4 and 5 give the statement of Target T7. The cell 1 is `localUniformizationPthRootStepCellOne_of_cited`, the cell 2 is `localUniformizationPthRootStepCellTwo_holds`, and the cell 3 is `localUniformizationPthRootStepCellThree_holds` (A1). The theorem does not prove the cells 4 and 5. -/
theorem localUniformizationPthRootStep_of_t7Hypotheses [hp : Fact p.Prime]
    (h : T7Hypotheses.{u} p n) : LocalUniformizationPthRootStep.{u} p n :=
  localUniformizationPthRootStep_of_cells
    (localUniformizationPthRootStepCellOne_of_cited hp.out h.trdegTwo h.three)
    (localUniformizationPthRootStepCellTwo_holds p n)
    (localUniformizationPthRootStepCellThree_holds p n) h.cellFour h.cellFive

/-- **Target T7 for `n ≥ 4` from the cells 4 and 5.** Let `p` be a prime and let `n ≥ 4`. The open statements of Target T7 in the cells 4 and 5 give the statement of Target T7. The cell 1 is empty for `n ≥ 4`, so no cited theorem is needed. The theorem does not prove the cells 4 and 5. -/
theorem localUniformizationPthRootStep_of_four_le [Fact p.Prime] (hn : 4 ≤ n)
    (h4 : LocalUniformizationPthRootStepCellFour.{u} p n)
    (h5 : LocalUniformizationPthRootStepCellFive.{u} p n) :
    LocalUniformizationPthRootStep.{u} p n := by
  refine localUniformizationPthRootStep_of_cells ?_ (localUniformizationPthRootStepCellTwo_holds p n)
    (localUniformizationPthRootStepCellThree_holds p n) h4 h5
  intro k K _ _ _ _ _ _ _ V _ _ _ _ h3
  have h3 : n ≤ 3 := h3
  omega

/-- **Target T7 for `n ≤ 3` from the cited theorems.** Let `p` be a prime and let `n ≤ 3`. The theorems of Lipman and of Cossart and Piltant (both cited) give the statement of Target T7 (Volume 9, Corollary 11.7.6 for the cell 1). -/
theorem localUniformizationPthRootStep_of_le_three (hp : p.Prime) (hn : n ≤ 3)
    (htwo : LocalUniformizationTrdegTwo.{u}) (hthree : localUniformization_three.{u}) :
    LocalUniformizationPthRootStep.{u} p n := by
  intro k K _ _ _ _ _ hK htr V _ _ hV hres hLU a ha L _ _ _ _ z hz hL W hW
  exact localUniformizationPthRootStepCellOne_of_cited hp htwo hthree k K hK htr V hV hres hn hLU a
    ha L z hz hL W hW

end Main

end T7Assembly

end Singularity
