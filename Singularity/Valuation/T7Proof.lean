/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T7Assembly
import Singularity.Valuation.T7Tower

/-!
# The proof of Target T7: the assembly with a regular center

This file is Level 8 and box A6 of the Lean work on Target T7 (milestone S14, issue #685). It states the end theorems of the milestone and names each input that is not proved in Lean.

Target T7 is one purely inseparable step `z ^ p = a` along a valuation of rank 1 with residue field `k` (`Singularity.LocalUniformizationPthRootStep p n`). Target T7 with a regular center, T7`^rc` (Volume 9, Definition 11.1.3 of the handbook), is `Singularity.RegularCenterPthRootStep p n` in `Singularity/Valuation/T7Tower.lean`: for each finite set `s ⊆ K`, a regular center of `V` that contains `s` gives a regular center of the extension `W` that contains `s`.

The plain statement T7 does not give local uniformization by itself. The tower of Temkin starts at a field `K₀` that depends on `s`, and on `K₀` it gives only one regular center, not local uniformization. So the argument with T7 is circular (Volume 9, Remark 11.1.9). The end theorems of this file use T7`^rc` in its place (Volume 9, Theorem 11.1.8).

## Main definitions

* `Singularity.RegularCenterPthRootStepOn p n C`: T7`^rc` for the pairs `(K, V)` with the property `C K V`.
* `Singularity.RegularCenterPthRootStepCellOne` to `Singularity.RegularCenterPthRootStepCellFive`: T7`^rc` in the cells 1 to 5 of Volume 9, Definition 11.1.4. The condition of each cell is the condition of the cell of Target T7 in `Singularity/Valuation/T7Assembly.lean`.
* `Singularity.T7RCHypotheses p n`: the cited theorems of Lipman and of Cossart and Piltant, and T7`^rc` in the cells 4 and 5 (open).

## Main results

* `Singularity.T7Proof.regularCenterPthRootStep_of_cells`: **the cell split for T7`^rc`.** The five cell statements give T7`^rc`.
* `Singularity.T7Proof.regularCenterPthRootStepCellOne_of_cited`: T7`^rc` in the cell 1, from the cited theorems.
* `Singularity.T7Proof.regularCenterPthRootStepCellTwo_holds`: T7`^rc` in the cell 2, with no hypothesis.
* `Singularity.T7Proof.regularCenterPthRootStepCellThree_holds`: T7`^rc` in the cell 3, with no hypothesis.
* `Singularity.T7Proof.regularCenterPthRootStepCellFour_of_notFinitelyGenerated` and `Singularity.T7Proof.regularCenterPthRootStepCellFive_of_cells`: T7`^rc` in the cells 4 and 5, from the kernel K2 and from the open cells `(r, s)` with `s ≥ 2`. K2 is proved in Lean, and the cell 4 is `Singularity.T3KernelTwo.regularCenterPthRootStepCellFour_holds`.
* `Singularity.T7Proof.regularCenterPthRootStep_of_t7RCHypotheses`: T7`^rc` from `T7RCHypotheses`.
* `Singularity.T7Proof.hasLocalUniformization_of_t7RCHypotheses`: **the end theorem (A6, Level 8).** The theorem of Temkin and `T7RCHypotheses p n` give local uniformization for each pair of the class `C(n, k)`.
* `Singularity.T7Proof.hasLocalUniformization_of_four_le`: **the end theorem for `n ≥ 4`.** The theorem of Temkin and T7`^rc` in the cells 4 and 5 give local uniformization for each pair of `C(n, k)`. No other input is used.
* `Singularity.T7Proof.hasLocalUniformization_of_le_three`: **the end theorem for `n ≤ 3`.** The cited theorems of Lipman and of Cossart and Piltant give local uniformization for each pair of `C(n, k)`. The theorem of Temkin is not used.
* `Singularity.T7Proof.localUniformizationPthRootStep_of_t7RCHypotheses` and `Singularity.T7Proof.localUniformizationPthRootStep_of_four_le'`: Target T7 from the same inputs (Volume 9, Exercise 11.1.2).

## The open inputs

The end theorems use exactly these inputs. Each one is a definition of a proposition, not an axiom.

* `Singularity.localUniformization_inseparable`: the theorem of Temkin [Tem13] (box C5 of #685). It is cited, and it is not proved in Lean.
* `Singularity.RegularCenterPthRootStepCellFour p n`: T7`^rc` in the cell 4 (box C2 of #685). The kernel K2 (`Singularity.LocalUniformizationDefectOneNotFinitelyGenerated p (n - 1)`) gives it. K2 is proved in Lean (`Singularity.T3KernelTwo.localUniformizationDefectOneNotFinitelyGenerated_holds`), so this input is proved (`Singularity.T3KernelTwo.regularCenterPthRootStepCellFour_holds`). This is a result of this project, and no reader outside the project has checked it.
* `Singularity.RegularCenterPthRootStepCellFive p n`: T7`^rc` in the cell 5 (box C1 of #685). It is open. The cells `(r, s)` with `r + s = n` and `s ≥ 2` (`Singularity.LocalUniformizationCellAlgClosed p r s`) give it.
* `Singularity.LocalUniformizationTrdegTwo` and `Singularity.localUniformization_three`: the theorems of Lipman [Abh56s] and of Cossart and Piltant [CP08], [CP09]. They are cited, and they are needed only for `n = 2` and `n = 3`.

The boxes C3 (`MJ(n, k)` for `n ≥ 2`) and C4 (good rings) are not inputs of the end theorems. They are routes to the cells 4 and 5, and they stay open.

## The proof

The cell split is the cell split of `Singularity/Valuation/T7Assembly.lean`. The rational rank `r` of `V` is a natural number with `r ≤ n`, so each pair lies in exactly one of the five cells (`Singularity.T7Proof.cell_cases`).

In a known cell, let `L = K(z)` with `z ^ p = a`, and let `W` be the valuation subring of `L` over `V`. The pair `(L, W)` lies in the cell of `(K, V)` (Volume 9, Corollary 11.2.7, `Singularity.T7Assembly.hasLocalUniformization_of_step`), and local uniformization is known for each pair of the cell. So `W` has local uniformization. Let `s ⊆ K` be finite, and let `A` be an affine model with `s ⊆ A ⊆ V` and a regular center. Then `s ⊆ V ⊆ W`, and local uniformization of `W` for the finite set `s` gives a regular center of `W` that contains `s` (`Singularity.T7Proof.hasRegularCenter_image_of_hasLocalUniformization`). This is Volume 9, Theorem 11.1.8, part 2. The regular center of `V` is used only to know that `s ⊆ V`.

* In the cell 1, local uniformization holds in each transcendence degree less than 4 (`Singularity.localUniformizationInDim_lt_four`), from the cited theorems for the degrees 2 and 3.
* In the cell 2, `W` is an Abhyankar valuation over the algebraically closed field `k`, and Volume 9, Theorem 13.7.5 (`Singularity.localUniformizationCellAlgClosed_abhyankar_holds`) gives local uniformization of `W`.
* In the cell 3, the value group of `W` is finitely generated, because `L/K` is finite (`Singularity.T7ClassGeneral.module_finite_valueGroup_comap_iff`, box B1). Target T1 (`Singularity.T1Proof.localUniformizationDefectOneFinitelyGenerated_holds`) gives local uniformization of `W`.

The end theorem is Volume 9, Theorem 11.1.8, part 1 (`Singularity.hasLocalUniformization_of_regularCenterPthRootStep`): the theorem of Temkin and T7`^rc` give local uniformization for each pair of `C(n, k)`. For `n ≤ 3` the cited theorems give local uniformization directly.

## What is not proved

* T7`^rc` in the cell 5 is open for `n ≥ 4`. So local uniformization in `C(n, k)` is not proved for `n ≥ 4`. T7`^rc` in the cell 4 is proved in Lean from the kernel K2 (`Singularity.T3KernelTwo.regularCenterPthRootStepCellFour_holds`). For `n = 4` this is the open case of local uniformization in dimension 4 for the pairs of `C(4, k)`.
* The theorem of Temkin and the theorems of Lipman and of Cossart and Piltant are cited. They are not proved in Lean.
* The file does not prove that T7 in a cell gives local uniformization in the cell. Remark 11.1.9 explains why the known argument is circular.

## References

* The handbook, Volume 9, Section 11.1 (Definitions 11.1.3 and 11.1.4, Theorem 11.1.8, Remark 11.1.9, Exercise 11.1.2) and Section 11.10 (the formal proof).
* [Tem13] M. Temkin, *Inseparable local uniformization*, J. Algebra 373 (2013).
* [Abh56s] S. S. Abhyankar, *Local uniformization on algebraic surfaces over ground fields of characteristic p ≠ 0*, Ann. of Math. 63 (1956).
* [CP08] V. Cossart and O. Piltant, *Resolution of singularities of threefolds in positive characteristic I*, J. Algebra 320 (2008).
* [CP09] V. Cossart and O. Piltant, *Resolution of singularities of threefolds in positive characteristic II*, J. Algebra 321 (2009).
-/

open IsLocalRing

universe u

namespace Singularity

section Statements

/-- **Target T7 with a regular center on a class of pairs.** Let `C` be a property of the pairs `(K, V)` of a field `K` and a valuation subring `V` of `K`. The statement is `Singularity.RegularCenterPthRootStep p n` (Volume 9, Definition 11.1.3) for the pairs `(K, V)` with `C K V`. This is a definition of a proposition, not an axiom. -/
def RegularCenterPthRootStepOn (p n : ℕ)
    (C : ∀ (K : Type u) [Field K], ValuationSubring K → Prop) : Prop :=
  ∀ (k K : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K],
    IsFunctionField k K → Algebra.trdeg k K = n →
      ∀ (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K],
        ringKrullDim V = 1 → Function.Surjective (algebraMap k (ResidueField V)) → C K V →
          ∀ a : K, (∀ b : K, b ^ p ≠ a) →
            ∀ (L : Type u) [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L] (z : L),
              z ^ p = algebraMap K L a → Algebra.adjoin K {z} = ⊤ →
                ∀ W : ValuationSubring L, W.comap (algebraMap K L) = V →
                  ∀ s : Finset K, HasRegularCenter k V (s : Set K) →
                    HasRegularCenter k W (algebraMap K L '' (s : Set K))

/-- **T7`^rc` in the cell 1** (Volume 9, Definitions 11.1.3 and 11.1.4): the statement `Singularity.RegularCenterPthRootStep p n` when `n ≤ 3`. The condition is the condition of `Singularity.LocalUniformizationPthRootStepCellOne`. This is a definition of a proposition, not an axiom. It follows from the cited theorems of Lipman and of Cossart and Piltant (`Singularity.T7Proof.regularCenterPthRootStepCellOne_of_cited`). -/
def RegularCenterPthRootStepCellOne (p n : ℕ) : Prop :=
  RegularCenterPthRootStepOn.{u} p n fun (K : Type u) [Field K] (_ : ValuationSubring K) =>
    n ≤ 3

/-- **T7`^rc` in the cell 2** (Volume 9, Definitions 11.1.3 and 11.1.4): the statement `Singularity.RegularCenterPthRootStep p n` when `n ≥ 4` and the rational rank of `V` is `n`. The condition is the condition of `Singularity.LocalUniformizationPthRootStepCellTwo`. This is a definition of a proposition, not an axiom. It is proved for a prime `p` (`Singularity.T7Proof.regularCenterPthRootStepCellTwo_holds`). -/
def RegularCenterPthRootStepCellTwo (p n : ℕ) : Prop :=
  RegularCenterPthRootStepOn.{u} p n fun (K : Type u) [Field K] (V : ValuationSubring K) =>
    4 ≤ n ∧ rationalRank V = n

/-- **T7`^rc` in the cell 3** (Volume 9, Definitions 11.1.3 and 11.1.4): the statement `Singularity.RegularCenterPthRootStep p n` when `n ≥ 4`, `r + 1 = n` for the rational rank `r` of `V`, and the value group of `V` is finitely generated. The condition is the condition of `Singularity.LocalUniformizationPthRootStepCellThree`. This is a definition of a proposition, not an axiom. It is proved for a prime `p` (`Singularity.T7Proof.regularCenterPthRootStepCellThree_holds`). -/
def RegularCenterPthRootStepCellThree (p n : ℕ) : Prop :=
  RegularCenterPthRootStepOn.{u} p n fun (K : Type u) [Field K] (V : ValuationSubring K) =>
    4 ≤ n ∧ rationalRank V + 1 = n ∧ Module.Finite ℤ (Additive V.ValueGroupˣ)

/-- **T7`^rc` in the cell 4** (Volume 9, Definitions 11.1.3 and 11.1.4): the statement `Singularity.RegularCenterPthRootStep p n` when `n ≥ 4`, `r + 1 = n` for the rational rank `r` of `V`, and the value group of `V` is not finitely generated. The condition is the condition of `Singularity.LocalUniformizationPthRootStepCellFour`. This is a definition of a proposition, not an axiom. The kernel K2 gives it (`Singularity.T7Proof.regularCenterPthRootStepCellFour_of_notFinitelyGenerated`). It is proved in Lean for a prime `p` (`Singularity.T3KernelTwo.regularCenterPthRootStepCellFour_holds`, box C2 of #685). -/
def RegularCenterPthRootStepCellFour (p n : ℕ) : Prop :=
  RegularCenterPthRootStepOn.{u} p n fun (K : Type u) [Field K] (V : ValuationSubring K) =>
    4 ≤ n ∧ rationalRank V + 1 = n ∧ ¬ Module.Finite ℤ (Additive V.ValueGroupˣ)

/-- **T7`^rc` in the cell 5** (Volume 9, Definitions 11.1.3 and 11.1.4): the statement `Singularity.RegularCenterPthRootStep p n` when `n ≥ 4` and `r + 2 ≤ n` for the rational rank `r` of `V`. The condition is the condition of `Singularity.LocalUniformizationPthRootStepCellFive`. This is a definition of a proposition, not an axiom. It is open (box C1 of #685). The cells `(r, s)` with `s ≥ 2` give it (`Singularity.T7Proof.regularCenterPthRootStepCellFive_of_cells`). -/
def RegularCenterPthRootStepCellFive (p n : ℕ) : Prop :=
  RegularCenterPthRootStepOn.{u} p n fun (K : Type u) [Field K] (V : ValuationSubring K) =>
    4 ≤ n ∧ rationalRank V + 2 ≤ n

/-- **The inputs of T7`^rc` that are not proved in Lean.** The fields `trdegTwo` and `three` are the cited theorems of `Singularity.T7Hypotheses`: local uniformization in transcendence degree 2 (Abhyankar [Abh56s], in the form of Volume 5, Proposition 3.1.2) and in transcendence degree 3 (Cossart and Piltant [CP08], [CP09]). They give the cell 1. The fields `cellFour` and `cellFive` are T7`^rc` in the cells 4 and 5 (boxes C2 and C1 of #685). The field `cellFive` is open. The field `cellFour` is proved in Lean (`Singularity.T3KernelTwo.regularCenterPthRootStepCellFour_holds`), and `Singularity.T3KernelTwo.t7RCHypotheses_of_cellFive` builds the structure without it. The cells 2 and 3 are not fields, because they are proved. So the structure is not proved. For `n ≤ 3` the open fields hold, because the cells 4 and 5 are empty (`Singularity.T7RCHypotheses.of_le_three`). -/
structure T7RCHypotheses (p n : ℕ) : Prop where
  /-- Local uniformization in transcendence degree 2 over each field (cited, Volume 5, Proposition 3.1.2). -/
  trdegTwo : LocalUniformizationTrdegTwo.{u}
  /-- Local uniformization in transcendence degree 3, the theorem of Cossart and Piltant (cited). -/
  three : localUniformization_three.{u}
  /-- T7`^rc` in the cell 4 (proved in Lean, `Singularity.T3KernelTwo.regularCenterPthRootStepCellFour_holds`). -/
  cellFour : RegularCenterPthRootStepCellFour.{u} p n
  /-- T7`^rc` in the cell 5 (open). -/
  cellFive : RegularCenterPthRootStepCellFive.{u} p n

end Statements

namespace T7Proof

variable {p n : ℕ}

section Split

/-- **T7`^rc` gives T7`^rc` on each class.** The statement on a class has one more hypothesis. -/
theorem regularCenterPthRootStepOn_of_regularCenterPthRootStep
    (h : RegularCenterPthRootStep.{u} p n)
    (C : ∀ (K : Type u) [Field K], ValuationSubring K → Prop) :
    RegularCenterPthRootStepOn.{u} p n C := by
  unfold RegularCenterPthRootStep at h
  intro k K _ _ _ _ _ hK htr V _ _ hV hres _ a ha L _ _ _ _ z hz hL W hW s hs
  exact h k K hK htr V hV hres a ha L z hz hL W hW s hs

/-- **Each pair lies in one of the five cells** (Volume 9, Definition 11.1.4). Let `trdeg_k K = n`, and let `V` have rank 1. Then one of the five conditions of the cells holds. The rational rank `r` of `V` is a natural number with `r ≤ n` (`Singularity.exists_rationalRank_eq_of_ringKrullDim_eq_one`). -/
theorem cell_cases {k K : Type u} [Field k] [Field K] [Algebra k K]
    (htr : Algebra.trdeg k K = n) (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K]
    (hV : ringKrullDim V = 1) :
    n ≤ 3 ∨ (4 ≤ n ∧ rationalRank V = n) ∨
      (4 ≤ n ∧ rationalRank V + 1 = n ∧ Module.Finite ℤ (Additive V.ValueGroupˣ)) ∨
        (4 ≤ n ∧ rationalRank V + 1 = n ∧ ¬ Module.Finite ℤ (Additive V.ValueGroupˣ)) ∨
          (4 ≤ n ∧ rationalRank V + 2 ≤ n) := by
  obtain ⟨r, -, hrn, hr⟩ := exists_rationalRank_eq_of_ringKrullDim_eq_one htr V hV
  rcases le_or_gt n 3 with hn | hn
  · exact Or.inl hn
  have hn4 : 4 ≤ n := hn
  rcases eq_or_ne r n with hs0 | hs0
  · exact Or.inr (Or.inl ⟨hn4, by rw [hr, hs0]⟩)
  rcases eq_or_ne (r + 1) n with hs1 | hs1
  · have hc : rationalRank V + 1 = n := by rw [hr, ← hs1, Nat.cast_add, Nat.cast_one]
    by_cases hfg : Module.Finite ℤ (Additive V.ValueGroupˣ)
    · exact Or.inr (Or.inr (Or.inl ⟨hn4, hc, hfg⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hn4, hc, hfg⟩)))
  · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨hn4, ?_⟩)))
    rw [hr]
    exact_mod_cast (by omega : r + 2 ≤ n)

/-- **The cell split for T7`^rc`.** The statements of T7`^rc` in the cells 1 to 5 give the statement `Singularity.RegularCenterPthRootStep p n`, because each pair lies in one of the five cells (`cell_cases`). The theorem does not prove a cell. -/
theorem regularCenterPthRootStep_of_cells
    (h1 : RegularCenterPthRootStepCellOne.{u} p n)
    (h2 : RegularCenterPthRootStepCellTwo.{u} p n)
    (h3 : RegularCenterPthRootStepCellThree.{u} p n)
    (h4 : RegularCenterPthRootStepCellFour.{u} p n)
    (h5 : RegularCenterPthRootStepCellFive.{u} p n) :
    RegularCenterPthRootStep.{u} p n := by
  unfold RegularCenterPthRootStep
  intro k K _ _ _ _ _ hK htr V _ _ hV hres a ha L _ _ _ _ z hz hL W hW s hs
  rcases cell_cases htr V hV with hc | hc | hc | hc | hc
  · exact h1 k K hK htr V hV hres hc a ha L z hz hL W hW s hs
  · exact h2 k K hK htr V hV hres hc a ha L z hz hL W hW s hs
  · exact h3 k K hK htr V hV hres hc a ha L z hz hL W hW s hs
  · exact h4 k K hK htr V hV hres hc a ha L z hz hL W hW s hs
  · exact h5 k K hK htr V hV hres hc a ha L z hz hL W hW s hs

/-- **T7`^rc` is the five cell statements.** The statement `Singularity.RegularCenterPthRootStep p n` holds if and only if the statements in the cells 1 to 5 hold. The theorem does not prove a cell. -/
theorem regularCenterPthRootStep_iff_cells :
    RegularCenterPthRootStep.{u} p n ↔
      RegularCenterPthRootStepCellOne.{u} p n ∧ RegularCenterPthRootStepCellTwo.{u} p n ∧
        RegularCenterPthRootStepCellThree.{u} p n ∧ RegularCenterPthRootStepCellFour.{u} p n ∧
          RegularCenterPthRootStepCellFive.{u} p n :=
  ⟨fun h => ⟨regularCenterPthRootStepOn_of_regularCenterPthRootStep h _,
    regularCenterPthRootStepOn_of_regularCenterPthRootStep h _,
    regularCenterPthRootStepOn_of_regularCenterPthRootStep h _,
    regularCenterPthRootStepOn_of_regularCenterPthRootStep h _,
    regularCenterPthRootStepOn_of_regularCenterPthRootStep h _⟩,
    fun h => regularCenterPthRootStep_of_cells h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2⟩

end Split

section Step

/-- **Local uniformization of `W` gives the regular center of T7`^rc`** (Volume 9, Theorem 11.1.8, part 2). Let `W` be a valuation subring of `L` over `V`, and let `V` have a regular center on an affine model of `K/k` that contains the finite set `s`. Then `s ⊆ V`, so the image of `s` lies in `W`. If `W` has local uniformization, then `W` has a regular center on an affine model of `L/k` that contains the image of `s`. -/
theorem hasRegularCenter_image_of_hasLocalUniformization {k K L : Type*} [Field k] [Field K]
    [Field L] [Algebra k K] [Algebra k L] [Algebra K L] {V : ValuationSubring K}
    {W : ValuationSubring L} (hW : W.comap (algebraMap K L) = V) (hLU : HasLocalUniformization k W)
    {s : Finset K} (hs : HasRegularCenter k V (s : Set K)) :
    HasRegularCenter k W (algebraMap K L '' (s : Set K)) := by
  classical
  obtain ⟨A, hA, -, hsA, -⟩ := hs
  have h := hLU (s.image (algebraMap K L)) fun x hx => by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    rw [← ValuationSubring.mem_comap, hW]
    exact hA ⟨y, hsA hy⟩
  rwa [Finset.coe_image] at h

end Step

section Cells

/-- **T7`^rc` in the cell 1, from the cited theorems.** Let `p` be a prime. The theorem of Lipman in transcendence degree 2 (`Singularity.LocalUniformizationTrdegTwo`, cited) and the theorem of Cossart and Piltant in transcendence degree 3 (`Singularity.localUniformization_three`, cited) give T7`^rc` in the cell 1. After the step, `W` has local uniformization (`Singularity.localUniformizationInDim_lt_four`). -/
theorem regularCenterPthRootStepCellOne_of_cited (hp : p.Prime)
    (htwo : LocalUniformizationTrdegTwo.{u}) (hthree : localUniformization_three.{u}) :
    RegularCenterPthRootStepCellOne.{u} p n := by
  have : Fact p.Prime := ⟨hp⟩
  intro k K _ _ _ _ _ hK htr V _ _ hV hres hn a _ L _ _ _ _ z hz hL W hW s hs
  have hn : n ≤ 3 := hn
  refine hasRegularCenter_image_of_hasLocalUniformization hW ?_ hs
  exact T7Assembly.hasLocalUniformization_of_step hK htr V hV hres hz hL W hW
    fun hL' htrL _ _ _ _ => localUniformizationInDim_lt_four p hp htwo hthree n (by omega) k L hL'
      htrL W

/-- **T7`^rc` in the cell 2, with no hypothesis.** For a prime `p` and each `n`, T7`^rc` holds in the cell 2. After the step, `W` lies in the cell `(n, 0)` over the algebraically closed field `k`, and Volume 9, Theorem 13.7.5 (`Singularity.localUniformizationCellAlgClosed_abhyankar_holds`) gives local uniformization of `W`. -/
theorem regularCenterPthRootStepCellTwo_holds (p n : ℕ) [Fact p.Prime] :
    RegularCenterPthRootStepCellTwo.{u} p n := by
  intro k K _ _ _ _ _ hK htr V _ _ hV hres hc a _ L _ _ _ _ z hz hL W hW s hs
  refine hasRegularCenter_image_of_hasLocalUniformization hW ?_ hs
  exact T7Assembly.hasLocalUniformization_of_step hK htr V hV hres hz hL W hW
    fun hL' htrL hW1 hresW hrW _ =>
      localUniformizationCellAlgClosed_abhyankar_holds p n k L hL' (by simpa using htrL) W hW1
        (residueTrdeg_eq_zero_of_surjective W hresW) (hrW.trans hc.2)

/-- **T7`^rc` in the cell 3, with no hypothesis.** For a prime `p` and each `n`, T7`^rc` holds in the cell 3. After the step, `W` has rank 1, residue field `k`, the rational rank `n - 1` and a finitely generated value group, because `L/K` is finite (`Singularity.T7ClassGeneral.module_finite_valueGroup_comap_iff`). Target T1 (`Singularity.T1Proof.localUniformizationDefectOneFinitelyGenerated_holds`) gives local uniformization of `W`. -/
theorem regularCenterPthRootStepCellThree_holds (p n : ℕ) [hp : Fact p.Prime] :
    RegularCenterPthRootStepCellThree.{u} p n := by
  intro k K _ _ _ _ _ hK htr V _ _ hV hres hc a _ L _ _ _ _ z hz hL W hW s hs
  obtain ⟨-, hc, hfg⟩ := hc
  obtain ⟨r, rfl, hr⟩ := T7Assembly.exists_eq_add_one_of_rationalRank_add_one_eq htr V hV hc
  have : ExpChar k p := ExpChar.prime hp.out
  have : ExpChar K p := expChar_of_injective_algebraMap (algebraMap k K).injective p
  have : ExpChar L p := expChar_of_injective_algebraMap (algebraMap k L).injective p
  have : FiniteDimensional K L :=
    T7ClassClosure.finiteDimensional_of_adjoin_eq_top hp.out.ne_zero hz hL
  have hfgW : Module.Finite ℤ (Additive W.ValueGroupˣ) :=
    (T7ClassGeneral.module_finite_valueGroup_comap_iff K W).1 (hW ▸ hfg)
  refine hasRegularCenter_image_of_hasLocalUniformization hW ?_ hs
  exact T7Assembly.hasLocalUniformization_of_step hK htr V hV hres hz hL W hW
    fun hL' htrL hW1 hresW hrW _ =>
      T1Proof.localUniformizationDefectOneFinitelyGenerated_holds p r k L hL' htrL W hW1 hresW hfgW
        (hrW.trans hr)

/-- **T7`^rc` in the cell 4, from the kernel K2.** Let `p` be a prime. The kernel K2 for `r = n - 1` (`Singularity.LocalUniformizationDefectOneNotFinitelyGenerated p (n - 1)`, Volume 9, Conjecture 2.7.11) gives T7`^rc` in the cell 4. After the step, the value group of `W` is not finitely generated, because the value group of `V` is a subgroup of it. K2 is proved in Lean (`Singularity.T3KernelTwo.localUniformizationDefectOneNotFinitelyGenerated_holds`), and the cell 4 is `Singularity.T3KernelTwo.regularCenterPthRootStepCellFour_holds`. -/
theorem regularCenterPthRootStepCellFour_of_notFinitelyGenerated [Fact p.Prime]
    (h : LocalUniformizationDefectOneNotFinitelyGenerated.{u} p (n - 1)) :
    RegularCenterPthRootStepCellFour.{u} p n := by
  intro k K _ _ _ _ _ hK htr V _ _ hV hres hc a _ L _ _ _ _ z hz hL W hW s hs
  obtain ⟨-, hc, hfg⟩ := hc
  obtain ⟨r, rfl, hr⟩ := T7Assembly.exists_eq_add_one_of_rationalRank_add_one_eq htr V hV hc
  rw [Nat.add_sub_cancel] at h
  refine hasRegularCenter_image_of_hasLocalUniformization hW ?_ hs
  exact T7Assembly.hasLocalUniformization_of_step hK htr V hV hres hz hL W hW
    fun hL' htrL hW1 hresW hrW hfgW =>
      h k L hL' htrL W hW1 (residueTrdeg_eq_zero_of_surjective W hresW) (hrW.trans hr)
        (fun hW' => hfg (hfgW hW'))

/-- **T7`^rc` in the cell 5, from the cells `(r, s)` with `s ≥ 2`.** Let `p` be a prime. Local uniformization in each cell `(r, s)` with `r + s = n` and `s ≥ 2` over the algebraically closed fields of characteristic `p` (`Singularity.LocalUniformizationCellAlgClosed p r s`, open for `n ≥ 4`) gives T7`^rc` in the cell 5. After the step, `W` lies in the cell `(r, s)` of `V`. -/
theorem regularCenterPthRootStepCellFive_of_cells [Fact p.Prime]
    (h : ∀ r s : ℕ, r + s = n → 2 ≤ s → LocalUniformizationCellAlgClosed.{u} p r s) :
    RegularCenterPthRootStepCellFive.{u} p n := by
  intro k K _ _ _ _ _ hK htr V _ _ hV hres hc a _ L _ _ _ _ z hz hL W hW s hs
  obtain ⟨-, hc⟩ := hc
  obtain ⟨r, -, hrn, hr⟩ := exists_rationalRank_eq_of_ringKrullDim_eq_one htr V hV
  have hr2 : r + 2 ≤ n := by
    rw [hr] at hc
    exact_mod_cast hc
  refine hasRegularCenter_image_of_hasLocalUniformization hW ?_ hs
  exact T7Assembly.hasLocalUniformization_of_step hK htr V hV hres hz hL W hW
    fun hL' htrL hW1 hresW hrW _ =>
      h r (n - r) (by omega) (by omega) k L hL' (by rwa [Nat.add_sub_cancel' hrn]) W hW1
        (residueTrdeg_eq_zero_of_surjective W hresW) (hrW.trans hr)

/-- **The cells 4 and 5 are empty for `n ≤ 3`.** Then T7`^rc` holds in the cell 4. -/
theorem regularCenterPthRootStepCellFour_of_le_three (hn : n ≤ 3) :
    RegularCenterPthRootStepCellFour.{u} p n := by
  intro k K _ _ _ _ _ _ _ V _ _ _ _ hc
  have hc : 4 ≤ n := hc.1
  omega

/-- **The cell 5 is empty for `n ≤ 3`.** Then T7`^rc` holds in the cell 5. -/
theorem regularCenterPthRootStepCellFive_of_le_three (hn : n ≤ 3) :
    RegularCenterPthRootStepCellFive.{u} p n := by
  intro k K _ _ _ _ _ _ _ V _ _ _ _ hc
  have hc : 4 ≤ n := hc.1
  omega

/-- **The cell 1 is empty for `n ≥ 4`.** Then T7`^rc` holds in the cell 1 with no cited theorem. -/
theorem regularCenterPthRootStepCellOne_of_four_le (hn : 4 ≤ n) :
    RegularCenterPthRootStepCellOne.{u} p n := by
  intro k K _ _ _ _ _ _ _ V _ _ _ _ hc
  have hc : n ≤ 3 := hc
  omega

end Cells

end T7Proof

open T7Proof

/-- **`T7RCHypotheses` for `n ≤ 3` from the cited theorems.** For `n ≤ 3` the cells 4 and 5 are empty, so the theorems of Lipman and of Cossart and Piltant give `T7RCHypotheses p n`. -/
theorem T7RCHypotheses.of_le_three {p n : ℕ} (hn : n ≤ 3)
    (htwo : LocalUniformizationTrdegTwo.{u}) (hthree : localUniformization_three.{u}) :
    T7RCHypotheses.{u} p n :=
  ⟨htwo, hthree, regularCenterPthRootStepCellFour_of_le_three hn,
    regularCenterPthRootStepCellFive_of_le_three hn⟩

namespace T7Proof

variable {p n : ℕ}

section Main

/-- **T7`^rc` from `T7RCHypotheses`.** Let `p` be a prime. The cited theorems of Lipman and of Cossart and Piltant and the open statements of T7`^rc` in the cells 4 and 5 give `Singularity.RegularCenterPthRootStep p n`. The cells 2 and 3 are proved. -/
theorem regularCenterPthRootStep_of_t7RCHypotheses [hp : Fact p.Prime]
    (h : T7RCHypotheses.{u} p n) : RegularCenterPthRootStep.{u} p n :=
  regularCenterPthRootStep_of_cells
    (regularCenterPthRootStepCellOne_of_cited hp.out h.trdegTwo h.three)
    (regularCenterPthRootStepCellTwo_holds p n) (regularCenterPthRootStepCellThree_holds p n)
    h.cellFour h.cellFive

/-- **T7`^rc` for `n ≥ 4` from the cells 4 and 5.** Let `p` be a prime and let `n ≥ 4`. The open statements of T7`^rc` in the cells 4 and 5 give `Singularity.RegularCenterPthRootStep p n`. No cited theorem is used, because the cell 1 is empty. -/
theorem regularCenterPthRootStep_of_four_le [Fact p.Prime] (hn : 4 ≤ n)
    (h4 : RegularCenterPthRootStepCellFour.{u} p n)
    (h5 : RegularCenterPthRootStepCellFive.{u} p n) : RegularCenterPthRootStep.{u} p n :=
  regularCenterPthRootStep_of_cells (regularCenterPthRootStepCellOne_of_four_le hn)
    (regularCenterPthRootStepCellTwo_holds p n) (regularCenterPthRootStepCellThree_holds p n) h4 h5

/-- **T7`^rc` for `n ≤ 3` from the cited theorems.** Let `p` be a prime and let `n ≤ 3`. The theorems of Lipman and of Cossart and Piltant give `Singularity.RegularCenterPthRootStep p n`. -/
theorem regularCenterPthRootStep_of_le_three [Fact p.Prime] (hn : n ≤ 3)
    (htwo : LocalUniformizationTrdegTwo.{u}) (hthree : localUniformization_three.{u}) :
    RegularCenterPthRootStep.{u} p n :=
  regularCenterPthRootStep_of_t7RCHypotheses (T7RCHypotheses.of_le_three hn htwo hthree)

/-- **Target T7 from `T7RCHypotheses`** (Volume 9, Exercise 11.1.2). Let `p` be a prime. The cited theorems and T7`^rc` in the cells 4 and 5 give `Singularity.LocalUniformizationPthRootStep p n`. -/
theorem localUniformizationPthRootStep_of_t7RCHypotheses [Fact p.Prime]
    (h : T7RCHypotheses.{u} p n) : LocalUniformizationPthRootStep.{u} p n :=
  localUniformizationPthRootStep_of_regularCenterPthRootStep p n
    (regularCenterPthRootStep_of_t7RCHypotheses h)

/-- **Target T7 for `n ≥ 4` from T7`^rc` in the cells 4 and 5** (Volume 9, Exercise 11.1.2). Let `p` be a prime and let `n ≥ 4`. T7`^rc` in the cells 4 and 5 gives `Singularity.LocalUniformizationPthRootStep p n`. -/
theorem localUniformizationPthRootStep_of_four_le' [Fact p.Prime] (hn : 4 ≤ n)
    (h4 : RegularCenterPthRootStepCellFour.{u} p n)
    (h5 : RegularCenterPthRootStepCellFive.{u} p n) : LocalUniformizationPthRootStep.{u} p n :=
  localUniformizationPthRootStep_of_regularCenterPthRootStep p n
    (regularCenterPthRootStep_of_four_le hn h4 h5)

end Main

section EndTheorems

variable [hp : Fact p.Prime] {k F : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field F]
  [Algebra k F] {V : ValuationSubring F} [Algebra k V] [IsScalarTower k V F]

/-- **The end theorem of Target T7 (box A6, Level 8).** Let `p` be a prime, let `k` be an algebraically closed field of characteristic `p`, and let `(F, V)` be in the class `C(n, k)`: `F/k` is a function field of transcendence degree `n`, and `V` has rank 1 and residue field `k`. Assume the theorem of Temkin (`Singularity.localUniformization_inseparable`, cited) and `T7RCHypotheses p n`: the cited theorems of Lipman and of Cossart and Piltant, and T7`^rc` in the cells 4 and 5 (open). Then `V` has local uniformization over `k`.

This is Volume 9, Theorem 11.1.8, part 1 (`Singularity.hasLocalUniformization_of_regularCenterPthRootStep`), with T7`^rc` from the cell split. The cells 2 and 3 of T7`^rc` are proved. -/
theorem hasLocalUniformization_of_t7RCHypotheses (htem : localUniformization_inseparable.{u})
    (h : T7RCHypotheses.{u} p n) (hV : IsInT7Class k n V) : HasLocalUniformization k V :=
  hasLocalUniformization_of_regularCenterPthRootStep htem
    (regularCenterPthRootStep_of_t7RCHypotheses h) hV

/-- **The end theorem of Target T7 for `n ≥ 4` (box A6, Level 8).** Let `p` be a prime, let `k` be an algebraically closed field of characteristic `p`, let `n ≥ 4`, and let `(F, V)` be in the class `C(n, k)`. Assume the theorem of Temkin (`Singularity.localUniformization_inseparable`, cited, box C5 of #685), T7`^rc` in the cell 4 (`Singularity.RegularCenterPthRootStepCellFour p n`, box C2, proved in Lean as `Singularity.T3KernelTwo.regularCenterPthRootStepCellFour_holds`) and T7`^rc` in the cell 5 (`Singularity.RegularCenterPthRootStepCellFive p n`, open, box C1). Then `V` has local uniformization over `k`. No other input is used. For `n = 4` this is local uniformization for the pairs of the open case in dimension 4. -/
theorem hasLocalUniformization_of_four_le (hn : 4 ≤ n)
    (htem : localUniformization_inseparable.{u}) (h4 : RegularCenterPthRootStepCellFour.{u} p n)
    (h5 : RegularCenterPthRootStepCellFive.{u} p n) (hV : IsInT7Class k n V) :
    HasLocalUniformization k V :=
  hasLocalUniformization_of_regularCenterPthRootStep htem
    (regularCenterPthRootStep_of_four_le hn h4 h5) hV

omit [IsAlgClosed k] in
include hp in
/-- **The end theorem of Target T7 for `n ≤ 3`.** Let `p` be a prime, let `k` be a field of characteristic `p`, let `n ≤ 3`, and let `(F, V)` be in the class `C(n, k)`. The cited theorems of Lipman (`Singularity.LocalUniformizationTrdegTwo`) and of Cossart and Piltant (`Singularity.localUniformization_three`) give local uniformization of `V` over `k` (`Singularity.localUniformizationInDim_lt_four`). The theorem of Temkin is not used. -/
theorem hasLocalUniformization_of_le_three (hn : n ≤ 3) (htwo : LocalUniformizationTrdegTwo.{u})
    (hthree : localUniformization_three.{u}) (hV : IsInT7Class k n V) :
    HasLocalUniformization k V :=
  localUniformizationInDim_lt_four p hp.out htwo hthree n (by omega) k F hV.isFunctionField
    hV.trdeg_eq V

end EndTheorems

end T7Proof

end Singularity
