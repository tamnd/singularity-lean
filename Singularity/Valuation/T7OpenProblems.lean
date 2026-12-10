/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T7Proof
import Singularity.Valuation.T7GoodRing
import Singularity.Valuation.T2Proof
import Singularity.Valuation.T5Perturb
import Singularity.Valuation.T3Main
import Singularity.Valuation.T7UnobstructedStep

/-!
# The cases of Target T7 that stay open

This file is part of the Lean work on Target T7 (milestone S14, issue #685). It serves the boxes C1 and C4 of #685. It states five statements of Volume 9, Section 11.9 of the handbook, and it proves the relations between them and the statements that are already in Lean. Problems 11.9.8 and 11.9.9 are solved by Theorem 7.14.1, part 1, and Lean proves them with no hypothesis.

## Main definitions

* `Singularity.RegularCenterPthRootStepCellFiveFour p`: Problem 11.9.6, T7`^rc` in the cell 5 for `n = 4`. It is open (box C1).
* `Singularity.LocalUniformizationNotCompleteFour p`: the kernel K3 for `n = 4`, in the form of the field `k3` of `Singularity.T6CellTableFour`. It is open.
* `Singularity.GoodRingTowerBase p m`: Problem 11.9.8, a good ring of the field `K₀` of the tower. Solved by Theorem 7.14.1, part 1 (box C4).
* `Singularity.GoodRingPthRootStepDefect p m`: Problem 11.9.9, a good ring across a step of case D for the wild fields. Solved by Theorem 7.14.1, part 1 (box C4).
* `Singularity.PropertyMPthRootStepWild p m`: the form M of Target T7 for the wild fields. It is solved by Theorem 7.14.1, part 1 (`Singularity.T7OpenProblems.propertyMPthRootStepWild_holds`).

## Main results

* `Singularity.T7OpenProblems.regularCenterPthRootStepCellFiveFour_iff`: given the theorem of Temkin and the complete case of Knaf and Kuhlmann, Problem 11.9.6 is equivalent to the kernel K3 for `n = 4` (Volume 9, Theorem 11.9.3, part 3).
* `Singularity.T7OpenProblems.regularCenterPthRootStepCellFive_iff_cells`: given the theorem of Temkin, T7`^rc` in the cell 5 is equivalent to local uniformization in the cells `(r, s)` with `s ≥ 2` (Volume 9, Theorem 11.1.8, part 3, for the cell 5).
* `Singularity.T7OpenProblems.goodRingTowerBase_of_propertyMWildCorankOne`: the half of Target T3 on the property M gives Problem 11.9.8.
* `Singularity.T7OpenProblems.goodRingTowerBase_iff`: given the rational case, the theorem of Temkin and the form M of Target T7, Problem 11.9.8 is equivalent to the half of Target T3 on the property M (Volume 9, Proposition 11.8.5, part 3).
* `Singularity.T7OpenProblems.goodRingPthRootStepDefect_iff`: given the rational case `Singularity.T3Assembly.RationalM`, Problem 11.9.9 is equivalent to the form M of Target T7 for the wild fields (Volume 9, Theorem 11.8.7).
* `Singularity.T7OpenProblems.goodRingPthRootStepDefect_of_propertyMWildCorankOne`: the half of Target T3 on the property M gives Problem 11.9.9.
* `Singularity.T7OpenProblems.goodRingTowerBase_holds` and `Singularity.T7OpenProblems.goodRingPthRootStepDefect_holds`: Problems 11.9.8 and 11.9.9 hold for each prime `p`, with no hypothesis.
* `Singularity.T7OpenProblems.exists_goodRing_iff_hasPropertyM_holds`, `Singularity.T7OpenProblems.hasPropertyM_of_propertyMPthRootStep_holds`, `Singularity.T7OpenProblems.goodRingPthRootStepDefect_iff_holds`, `Singularity.T7OpenProblems.propertyMRamifiedRadicalStep_holds`, `Singularity.T7OpenProblems.propertyMPthRootStepRamified_holds` and `Singularity.T7OpenProblems.propertyMPthRootStep_iff_defect_holds`: the results above with the rational case and the form M of Target T7 put in, with no named hypothesis.
* `Singularity.T7OpenProblems.hasPropertyM_of_pow_eq`: the field of a step `z ^ p = a` over a field of the class has the property M, with no hypothesis on `K` (Lemma 11.8.1, part 4, and Theorem 7.14.1, part 1).
* `Singularity.T7OpenProblems.propertyMPthRootStep_holds`, `Singularity.T7OpenProblems.propertyMPthRootStepDefect_holds`, `Singularity.T7OpenProblems.propertyMPthRootStepWild_holds` and `Singularity.T7OpenProblems.propertyMObstructedStep_holds`: the form M of Target T7 (Definition 11.8.2), its case D (Theorem 11.8.7, statement 2, and Problem 2.8.19 in the form M), its form for the wild fields, and Problem 11.29.17 in the form M hold for each `p` and each `r`, with no hypothesis. They are solved by Theorem 7.14.1, part 1, with Theorem 5.1.1 for the tame fields. The form for the wild fields needs only Theorem 7.14.1, part 1.

The theorem of Temkin (`Singularity.localUniformization_inseparable`) and the complete case (`Singularity.LocalUniformizationCompleteCase`) are cited. The rational case (`Singularity.T3Assembly.RationalM`) and the half of Target T3 on the property M (`Singularity.PropertyMWildCorankOne`) are explicit hypotheses here. Both are proved in Lean in `Singularity/Valuation/T3Main.lean` (`Singularity.T3Main.t3Hypotheses_holds` and `Singularity.T3Main.propertyMWildCorankOne_holds`). This is a result of this project, and no reader outside the project has checked it. The form M of Target T7 and its cases are solved by Theorem 7.14.1, part 1, and the theorems of the last section prove them with no hypothesis.
-/

open IsLocalRing IntermediateField Module

universe u

namespace Singularity

section Statements

/-- **The kernel K3 for `n = 4`** (Volume 9, Conjecture 2.7.12 of the handbook): for each prime `p`, each `r ≤ 2` and `s = 4 - r`, local uniformization in the cell `(r, s)` over the algebraically closed fields of characteristic `p`, for the valuations that are not in the complete case. This is the field `k3` of `Singularity.T6CellTableFour` for one `p`. This is a definition of a proposition, not an axiom. It is open. -/
def LocalUniformizationNotCompleteFour (p : ℕ) : Prop :=
  ∀ r s : ℕ, r + s = 4 → r ≤ 2 → LocalUniformizationNotCompleteCell.{u} p r s

/-- **Problem 11.9.6 (Target T7 in the cell 5)** (Volume 9 of the handbook). Let `n = 4`. Prove T7`^rc` in the cell 5. The cell 5 for `n = 4` is the set of the pairs with rational rank `r ≤ 2`. This is the statement `Singularity.RegularCenterPthRootStepCellFive p 4`. The handbook says that it is equivalent to the kernel K3 (`Singularity.LocalUniformizationNotCompleteFour p`). In Lean this needs the theorem of Temkin and the complete case as hypotheses (`Singularity.T7OpenProblems.regularCenterPthRootStepCellFiveFour_iff`). This is a definition of a proposition, not an axiom. It is open (box C1 of #685). -/
def RegularCenterPthRootStepCellFiveFour (p : ℕ) : Prop :=
  RegularCenterPthRootStepCellFive.{u} p 4

open scoped Classical in
/-- **Problem 11.9.8 (a good ring of `K₀`)** (Volume 9 of the handbook). Let `k` be an algebraically closed field with `CharP k p`, let `F` be a function field over `k` of transcendence degree `m + 1`, and let `V` be a valuation of `F/k` of rank 1 with residue field `k` and rational rank `m`. Let `V` be wild: no `m` elements of the value group are independent modulo `p`. Let `s ⊆ V` be finite. Let `K₀` be a field between `k` and `F` with `y ^ q ∈ K₀` for each `y ∈ F`, where `q = p ^ N`, and let `V ∩ K₀` have a regular center on an affine model of `K₀/k` that contains the elements `y ^ q` for `y ∈ s`. Then `K₀` has a good ring for `V ∩ K₀`.

The handbook takes `K₀ = L ^ q` for the field `L` of the theorem of Temkin (Proposition 11.1.6). The field `K₀` of `Singularity.IsInT7Class.exists_pthRoot_tower` has the properties above. The statement here asks the conclusion for each such field `K₀`. This is a little stronger than the handbook, which asks it only for the field that the tower gives. The handbook problem is the case `m ≥ 3`. This is a definition of a proposition, not an axiom. It is solved by Theorem 7.14.1, part 1, and Lean proves it for each prime `p` as `Singularity.T7OpenProblems.goodRingTowerBase_holds` (box C4 of #685). -/
def GoodRingTowerBase (p m : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F],
    IsFunctionField k F → Algebra.trdeg k F = (m + 1 : ℕ) →
      ∀ (V : ValuationSubring F) [Algebra k V] [IsScalarTower k V F],
        ringKrullDim V = 1 → Function.Surjective (algebraMap k (ResidueField V)) →
          rationalRank V = m → (¬ ∃ g : Fin m → Additive V.ValueGroupˣ, IsIndependentModP p g) →
            ∀ s : Finset F, (∀ x ∈ s, x ∈ V) →
              ∀ (N : ℕ) (K₀ : IntermediateField k F) (hK₀ : ∀ y : F, y ^ p ^ N ∈ K₀),
                HasRegularCenter k (V.comap (algebraMap K₀ F))
                    ((s.image fun y => (⟨y ^ p ^ N, hK₀ y⟩ : K₀)) : Set K₀) →
                  ∃ (A : Subalgebra k K₀) (x : Fin m → A) (t : A),
                    IsGoodRing (V.comap (algebraMap K₀ F)) A x t

/-- **Problem 11.9.9 (the step of case D with a good ring below)** (Volume 9 of the handbook). Let `k` be an algebraically closed field with `CharP k p`, let `K` be a function field over `k` of transcendence degree `m + 1`, and let `V` be a valuation of `K/k` of rank 1 with residue field `k` and rational rank `m`. Let `V` be wild: no `m` elements of the value group are independent modulo `p`. Let `K` have a good ring for `V`. Let `a ∈ K` not be a `p`-th power, and let the step be in case D: `A(a)` has no largest element (`Singularity.HasBestPthPowerApproximation`). Let `L = K[z]` with `z ^ p = a`, and let `W` be a valuation subring of `L` over `V`. Then `L` has a good ring for `W`.

The handbook problem is the case `m ≥ 3`. By Theorem 11.8.7 it is the form M of Target T7 for the wild fields (`Singularity.T7OpenProblems.goodRingPthRootStepDefect_iff`). This is a definition of a proposition, not an axiom. It is solved by Theorem 7.14.1, part 1, and Lean proves it for each prime `p` as `Singularity.T7OpenProblems.goodRingPthRootStepDefect_holds` (box C4 of #685). -/
def GoodRingPthRootStepDefect (p m : ℕ) : Prop :=
  ∀ (k K : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K],
    IsFunctionField k K → Algebra.trdeg k K = (m + 1 : ℕ) →
      ∀ (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K],
        ringKrullDim V = 1 → Function.Surjective (algebraMap k (ResidueField V)) →
          rationalRank V = m → (¬ ∃ g : Fin m → Additive V.ValueGroupˣ, IsIndependentModP p g) →
            (∃ (A : Subalgebra k K) (x : Fin m → A) (t : A), IsGoodRing V A x t) →
              ∀ a : K, (∀ b : K, b ^ p ≠ a) → ¬ HasBestPthPowerApproximation p V a →
                ∀ (L : Type u) [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L]
                  (z : L), z ^ p = algebraMap K L a → Algebra.adjoin K {z} = ⊤ →
                    ∀ W : ValuationSubring L, W.comap (algebraMap K L) = V →
                      ∃ (A' : Subalgebra k L) (x' : Fin m → A') (t' : A'), IsGoodRing W A' x' t'

/-- **The form M of Target T7 for the wild fields** (Volume 9, Definition 11.8.2 and Theorem 11.8.7 of the handbook). This is `Singularity.PropertyMPthRootStep p m` for the valuations `V` such that no `m` elements of the value group are independent modulo `p`. This is a definition of a proposition, not an axiom. It is solved by Theorem 7.14.1, part 1, and proved in Lean for each `p` as `Singularity.T7OpenProblems.propertyMPthRootStepWild_holds`. -/
def PropertyMPthRootStepWild (p m : ℕ) : Prop :=
  ∀ (k K : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K],
    IsFunctionField k K → Algebra.trdeg k K = (m + 1 : ℕ) →
      ∀ (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K],
        ringKrullDim V = 1 → Function.Surjective (algebraMap k (ResidueField V)) →
          rationalRank V = m → (¬ ∃ g : Fin m → Additive V.ValueGroupˣ, IsIndependentModP p g) →
            HasPropertyM k V → ∀ a : K, (∀ b : K, b ^ p ≠ a) →
              ∀ (L : Type u) [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L] (z : L),
                z ^ p = algebraMap K L a → Algebra.adjoin K {z} = ⊤ →
                  ∀ W : ValuationSubring L, W.comap (algebraMap K L) = V → HasPropertyM k W

end Statements

namespace T7OpenProblems

open T7Tower

/-! ### Helpers -/

section Helpers

/-- The image of `k` in `L` lies in each valuation subring `W` of `L` over `V`. -/
theorem algebraMap_mem_of_comap_eq {k K L : Type*} [Field k] [Field K] [Field L] [Algebra k K]
    [Algebra k L] [Algebra K L] [IsScalarTower k K L] {V : ValuationSubring K} [Algebra k V]
    [IsScalarTower k V K] {W : ValuationSubring L} (hW : W.comap (algebraMap K L) = V) (c : k) :
    algebraMap k L c ∈ W := by
  rw [IsScalarTower.algebraMap_apply k K L, ← ValuationSubring.mem_comap, hW,
    IsScalarTower.algebraMap_apply k V K]
  exact (algebraMap k V c).2

/-- **The class goes up a step `z ^ p = a`.** Let `L = K[z]` with `z ^ p = a`, and let `W` be a valuation subring of `L` over `V`. If `(K, V)` is in the class `C(n, k)`, then `(L, W)` is in the class `C(n, k)`, and `W` has the rational rank of `V`. -/
theorem isInT7Class_of_pthRoot {p n : ℕ} [hp : Fact p.Prime] {k K L : Type u} [Field k]
    [IsAlgClosed k] [Field K] [Field L] [Algebra k K] [Algebra k L] [Algebra K L]
    [IsScalarTower k K L] {V : ValuationSubring K} [Algebra k V] [IsScalarTower k V K]
    {W : ValuationSubring L} [Algebra k W] [IsScalarTower k W L] (hV : IsInT7Class k n V)
    {a : K} {z : L} (hz : z ^ p = algebraMap K L a) (hL : Algebra.adjoin K {z} = ⊤)
    (hW : W.comap (algebraMap K L) = V) :
    IsInT7Class k n W ∧ rationalRank W = rationalRank V := by
  have : FiniteDimensional K L :=
    T7ClassClosure.finiteDimensional_of_adjoin_eq_top hp.out.ne_zero hz hL
  refine ⟨hV.of_finiteDimensional hW, ?_⟩
  rw [← hW, T7ClassGeneral.rationalRank_comap_eq_of_finiteDimensional]

variable {p m : ℕ} {k K : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K]
  {V : ValuationSubring K} [Algebra k V] [IsScalarTower k V K]

/-- **The property M gives a good ring** (Volume 9, Lemma 3.50.6 of the handbook, from `Singularity.T7GoodRing.exists_isGoodRing_of_hasPropertyM`). Let `(K, V)` be in the class `C(m + 1, k)` with rational rank `m`. If `K` has the property M for `V`, then `K` has a good ring for `V`. -/
theorem exists_goodRing_of_hasPropertyM (hV : IsInT7Class k (m + 1) V) (hr : rationalRank V = m)
    (hM : HasPropertyM k V) : ∃ (A : Subalgebra k K) (x : Fin m → A) (t : A), IsGoodRing V A x t := by
  obtain ⟨A, x, t, hA, -⟩ := T7GoodRing.exists_isGoodRing_of_hasPropertyM hV.trdeg_eq
    hV.surjective_algebraMap_residueField hr hM (Z := ∅) (by simp)
  exact ⟨A, x, t, hA⟩

/-- **A good ring is the property M, from the rational case** (Volume 9, Proposition 3.50.7 and Lemma 3.50.6 of the handbook). Let `p` be a prime, and let `(K, V)` be in the class `C(m + 1, k)` with rational rank `m`. Assume `Singularity.T3Assembly.RationalM p m` (proved in Lean, `Singularity.T3Main.t3Hypotheses_holds`). Then `K` has a good ring for `V` if and only if `K` has the property M for `V`. -/
theorem exists_goodRing_iff_hasPropertyM [Fact p.Prime] (hM : T3Assembly.RationalM.{u} p m)
    (hV : IsInT7Class k (m + 1) V) (hr : rationalRank V = m) :
    (∃ (A : Subalgebra k K) (x : Fin m → A) (t : A), IsGoodRing V A x t) ↔ HasPropertyM k V := by
  refine ⟨fun ⟨A, x, t, h⟩ => ?_, exists_goodRing_of_hasPropertyM hV hr⟩
  exact T7GoodRing.propertyMOfGoodRing p m hM k K hV.isFunctionField hV.trdeg_eq V
    hV.ringKrullDim_eq hV.surjective_algebraMap_residueField hr A x t h

/-- **The half of Target T3 on the property M gives the property M** (Volume 9, Proposition 11.9.4 and Problem 11.9.5 of the handbook). Let `p` be a prime, and let `(K, V)` be in the class `C(m + 1, k)` with rational rank `m`. Assume `Singularity.PropertyMWildCorankOne p m`. It is proved in Lean (`Singularity.T3Main.propertyMWildCorankOne_holds`). Then `K` has the property M for `V`. The tame case is `Singularity.T2Proof.propertyMTameCorankOne_holds`. -/
theorem hasPropertyM_of_propertyMWildCorankOne [Fact p.Prime]
    (h : PropertyMWildCorankOne.{u} p m) (hV : IsInT7Class k (m + 1) V)
    (hr : rationalRank V = m) : HasPropertyM k V := by
  by_cases hw : ∃ g : Fin m → Additive V.ValueGroupˣ, IsIndependentModP p g
  · exact T2Proof.propertyMTameCorankOne_holds p m k K hV.isFunctionField hV.trdeg_eq V
      hV.ringKrullDim_eq hV.surjective_algebraMap_residueField hr hw
  · exact h k K hV.isFunctionField hV.trdeg_eq V hV.ringKrullDim_eq
      hV.surjective_algebraMap_residueField hr hw

end Helpers

/-- **The property M goes through a trivial extension.** Let `L/K` be an extension with `K = L`. If `K` has the property M for `W ∩ K`, then `L` has the property M for `W`. -/
theorem hasPropertyM_of_bot_eq_top {k K L : Type*} [Field k] [Field K] [Field L] [Algebra k K]
    [Algebra k L] [Algebra K L] [IsScalarTower k K L] (hbot : (⊥ : IntermediateField K L) = ⊤)
    (W : ValuationSubring L) (hW : HasPropertyM k (W.comap (algebraMap K L))) :
    HasPropertyM k W := by
  have hsurj : Function.Surjective (algebraMap K L) := fun x => by
    have hx : x ∈ (⊥ : IntermediateField K L) := hbot ▸ IntermediateField.mem_top
    exact IntermediateField.mem_bot.1 hx
  let e : K ≃ₐ[k] L := AlgEquiv.ofBijective (IsScalarTower.toAlgHom k K L)
    ⟨(algebraMap K L).injective, hsurj⟩
  exact T5Perturb.hasPropertyM_of_algEquiv e (fun _ => Iff.rfl) hW

/-! ### Towers in the class -/

section Tower

attribute [local instance] isScalarTower_intermediateField

variable {p n m : ℕ} [hp : Fact p.Prime] {k F : Type u} [Field k] [IsAlgClosed k] [CharP k p]
  [Field F] [Algebra k F] {V : ValuationSubring F} [Algebra k V] [IsScalarTower k V F]

/-- **Theorem 2.8.3, part 4, for a part of the class.** Let `(F, V)` be in the class `C(n, k)`, and let `K` be a field between `k` and `F` such that `F/K` is finite and purely inseparable. Let `C` be a property of the pairs such that `C` holds for `V ∩ K'` for each field `K'` with `[F : K'] < ∞`. Assume T7`^rc` for the pairs with the property `C` (`Singularity.RegularCenterPthRootStepOn p n C`). If `V ∩ K` has a regular center on an affine model of `K/k` that contains `s`, then `V` has a regular center on an affine model of `F/k` that contains the image of `s`. The proof is the proof of `Singularity.IsInT7Class.hasRegularCenter_of_regularCenterPthRootStep`. -/
theorem hasRegularCenter_of_regularCenterPthRootStepOn
    {C : ∀ (K : Type u) [Field K], ValuationSubring K → Prop}
    (hstep : RegularCenterPthRootStepOn.{u} p n C) (hV : IsInT7Class k n V)
    (hC : ∀ (K : Type u) [Field K] [Algebra K F] [FiniteDimensional K F],
      C K (V.comap (algebraMap K F)))
    {K : Type u} [Field K] [Algebra k K] [Algebra K F] [IsScalarTower k K F]
    [FiniteDimensional K F] [IsPurelyInseparable K F] (s : Finset K)
    (h : HasRegularCenter k (V.comap (algebraMap K F)) (s : Set K)) :
    HasRegularCenter k V (algebraMap K F '' (s : Set K)) := by
  classical
  suffices H : ∀ d : ℕ, ∀ (K : Type u) [Field K] [Algebra k K] [Algebra K F]
      [IsScalarTower k K F] [FiniteDimensional K F] [IsPurelyInseparable K F], finrank K F = d →
        ∀ s : Finset K, HasRegularCenter k (V.comap (algebraMap K F)) (s : Set K) →
          HasRegularCenter k V (algebraMap K F '' (s : Set K)) from H _ K rfl s h
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro K _ _ _ _ _ _ hd s h
  by_cases hbot : (⊥ : IntermediateField K F) = ⊤
  · exact hasRegularCenter_of_bot_eq_top hbot V h
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  obtain ⟨r, E, θ, hE0, hEr, hstepE⟩ := exists_purelyInseparable_tower_from (K := K) p V ⊥
  have hr : r ≠ 0 := by
    rintro rfl
    exact hbot (hE0.symm.trans hEr)
  set M := E 1
  have hM : finrank K M = p := by
    obtain ⟨-, -, -, hrel, -⟩ := hstepE 0 (by omega)
    rwa [hE0, IntermediateField.relfinrank_bot_left] at hrel
  have hlt : finrank M F < d := by
    rw [← hd, ← Module.finrank_mul_finrank K M F, hM]
    exact lt_mul_of_one_lt_left Module.finrank_pos hp.out.one_lt
  have hWM : HasRegularCenter k (V.comap (algebraMap M F)) (algebraMap K M '' (s : Set K)) := by
    let _ := comapAlgebra (k := k) (V := V) K
    have : IsScalarTower k (V.comap (algebraMap K F)) K :=
      IsScalarTower.of_algebraMap_eq fun _ => rfl
    have hK : IsInT7Class k n (V.comap (algebraMap K F)) := hV.comap_of_finiteDimensional rfl
    obtain ⟨a, θ, ha, hθ, hadj⟩ := exists_adjoin_eq_top_not_pow_of_finrank_eq (p := p) hM
    have hW : (V.comap (algebraMap M F)).comap (algebraMap K M) = V.comap (algebraMap K F) := by
      rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]
    exact hstep k K hK.isFunctionField hK.trdeg_eq _ hK.ringKrullDim_eq
      hK.surjective_algebraMap_residueField (hC K) a ha M θ hθ hadj _ hW s h
  rw [← Finset.coe_image] at hWM
  have h' := ih _ hlt M rfl _ hWM
  have hcomp : (fun x => algebraMap M F (algebraMap K M x)) = algebraMap K F :=
    funext fun x => (IsScalarTower.algebraMap_apply K M F x).symm
  rwa [Finset.coe_image, Set.image_image, hcomp] at h'

/-- **Theorem 11.1.8, part 1, for a part of the class.** Let `(F, V)` be in the class `C(n, k)`, and let `C` be a property of the pairs such that `C` holds for `V ∩ K` for each field `K` with `[F : K] < ∞`. Assume the theorem of Temkin (`Singularity.localUniformization_inseparable`, cited) and T7`^rc` for the pairs with the property `C`. Then `V` has local uniformization over `k`. -/
theorem hasLocalUniformization_of_regularCenterPthRootStepOn
    {C : ∀ (K : Type u) [Field K], ValuationSubring K → Prop}
    (htem : localUniformization_inseparable.{u}) (hstep : RegularCenterPthRootStepOn.{u} p n C)
    (hV : IsInT7Class k n V)
    (hC : ∀ (K : Type u) [Field K] [Algebra K F] [FiniteDimensional K F],
      C K (V.comap (algebraMap K F))) :
    HasLocalUniformization k V := by
  classical
  intro s hs
  obtain ⟨N, K₀, hK₀, _, _, h₀, -, -⟩ := hV.exists_pthRoot_tower htem s hs
  have h₁ := hasRegularCenter_of_regularCenterPthRootStepOn hstep hV hC _ h₀
  have h₂ := h₁.union_of_pow_mem s fun x hx => ⟨p ^ N, pow_ne_zero _ hp.out.ne_zero, by
    rw [Finset.coe_image, Set.image_image]
    exact ⟨x, hx, rfl⟩⟩
  exact h₂.mono Set.subset_union_right

/-- **The form M of Target T7 moves the property M up a purely inseparable tower in the class** (Volume 9, Proposition 11.8.5, part 3, of the handbook). Let `(F, V)` be in the class `C(m + 1, k)` with rational rank `m`, and let `K` be a field between `k` and `F` such that `F/K` is finite and purely inseparable. Assume the form M of Target T7 (`Singularity.PropertyMPthRootStep p m`). If `K` has the property M for `V ∩ K`, then `F` has the property M for `V`. The proof is an induction on `[F : K]`, as in `Singularity.IsInT7Class.hasLocalUniformization_of_localUniformizationPthRootStep`. -/
theorem hasPropertyM_of_propertyMPthRootStep (hstep : PropertyMPthRootStep.{u} p m)
    (hV : IsInT7Class k (m + 1) V) (hr : rationalRank V = m) {K : Type u} [Field K] [Algebra k K]
    [Algebra K F] [IsScalarTower k K F] [FiniteDimensional K F] [IsPurelyInseparable K F]
    (h : HasPropertyM k (V.comap (algebraMap K F))) : HasPropertyM k V := by
  classical
  suffices H : ∀ d : ℕ, ∀ (K : Type u) [Field K] [Algebra k K] [Algebra K F]
      [IsScalarTower k K F] [FiniteDimensional K F] [IsPurelyInseparable K F], finrank K F = d →
        HasPropertyM k (V.comap (algebraMap K F)) → HasPropertyM k V from H _ K rfl h
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro K _ _ _ _ _ _ hd h
  by_cases hbot : (⊥ : IntermediateField K F) = ⊤
  · exact hasPropertyM_of_bot_eq_top hbot V h
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  obtain ⟨r, E, θ, hE0, hEr, hstepE⟩ := exists_purelyInseparable_tower_from (K := K) p V ⊥
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact hbot (hE0.symm.trans hEr)
  set M := E 1
  have hM : finrank K M = p := by
    obtain ⟨-, -, -, hrel, -⟩ := hstepE 0 (by omega)
    rwa [hE0, IntermediateField.relfinrank_bot_left] at hrel
  have hlt : finrank M F < d := by
    rw [← hd, ← Module.finrank_mul_finrank K M F, hM]
    exact lt_mul_of_one_lt_left Module.finrank_pos hp.out.one_lt
  refine ih _ hlt M rfl ?_
  let _ := comapAlgebra (k := k) (V := V) K
  have : IsScalarTower k (V.comap (algebraMap K F)) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hK : IsInT7Class k (m + 1) (V.comap (algebraMap K F)) := hV.comap_of_finiteDimensional rfl
  obtain ⟨a, z, ha, hz, hadj⟩ := exists_adjoin_eq_top_not_pow_of_finrank_eq (p := p) hM
  have hW : (V.comap (algebraMap M F)).comap (algebraMap K M) = V.comap (algebraMap K F) := by
    rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]
  exact hstep k K hK.isFunctionField hK.trdeg_eq _ hK.ringKrullDim_eq
    hK.surjective_algebraMap_residueField
    ((T7ClassGeneral.rationalRank_comap_eq_of_finiteDimensional V).trans hr) h a ha M z hz hadj _ hW

end Tower

/-! ### Problem 11.9.6: the cell 5 -/

section CellFive

variable {p n : ℕ} [Fact p.Prime]

/-- **T7`^rc` in the cell 5 gives local uniformization in the cells `(r, s)` with `s ≥ 2`** (Volume 9, Theorem 11.1.8, part 3, of the handbook, for the cell 5). Let `p` be a prime, let `n ≥ 4`, and let `r + s = n` with `s ≥ 2`. Assume the theorem of Temkin (cited) and T7`^rc` in the cell 5. Then local uniformization holds in the cell `(r, s)` over the algebraically closed fields of characteristic `p`. Each field `K` with `[F : K] < ∞` keeps the rational rank `r`, so it stays in the cell 5. -/
theorem localUniformizationCellAlgClosed_of_regularCenterPthRootStepCellFive (hn : 4 ≤ n)
    (htem : localUniformization_inseparable.{u}) (h5 : RegularCenterPthRootStepCellFive.{u} p n)
    {r s : ℕ} (hrs : r + s = n) (hs : 2 ≤ s) : LocalUniformizationCellAlgClosed.{u} p r s := by
  intro k K _ _ _ _ _ hK htr V _ _ hV h0 hr
  have hVc : IsInT7Class k n V :=
    ⟨hK, by rw [htr, hrs], hV, (surjective_algebraMap_residueField_iff V).2 h0⟩
  refine hasLocalUniformization_of_regularCenterPthRootStepOn htem h5 hVc fun K₀ _ _ _ => ⟨hn, ?_⟩
  rw [T7ClassGeneral.rationalRank_comap_eq_of_finiteDimensional, hr]
  exact_mod_cast (by omega : r + 2 ≤ n)

/-- **T7`^rc` in the cell 5 and the cells `(r, s)` with `s ≥ 2`** (Volume 9, Theorem 11.1.8, part 3, of the handbook, for the cell 5). Let `p` be a prime and `n ≥ 4`. Assume the theorem of Temkin (cited). Then T7`^rc` holds in the cell 5 if and only if local uniformization holds in each cell `(r, s)` with `r + s = n` and `s ≥ 2` over the algebraically closed fields of characteristic `p`. -/
theorem regularCenterPthRootStepCellFive_iff_cells (hn : 4 ≤ n)
    (htem : localUniformization_inseparable.{u}) :
    RegularCenterPthRootStepCellFive.{u} p n ↔
      ∀ r s : ℕ, r + s = n → 2 ≤ s → LocalUniformizationCellAlgClosed.{u} p r s :=
  ⟨fun h5 _ _ hrs hs =>
    localUniformizationCellAlgClosed_of_regularCenterPthRootStepCellFive hn htem h5 hrs hs,
    T7Proof.regularCenterPthRootStepCellFive_of_cells⟩

/-- **The kernel K3 and the complete case give Problem 11.9.6** (Volume 9, Theorem 11.9.3, part 3, of the handbook, the "if" direction). Let `p` be a prime. The complete case of Knaf and Kuhlmann (`Singularity.LocalUniformizationCompleteCase p`, cited) and the kernel K3 for `n = 4` give T7`^rc` in the cell 5 for `n = 4`. -/
theorem regularCenterPthRootStepCellFiveFour_of_completeCase
    (hc : LocalUniformizationCompleteCase.{u} p) (h : LocalUniformizationNotCompleteFour.{u} p) :
    RegularCenterPthRootStepCellFiveFour.{u} p :=
  T7Proof.regularCenterPthRootStepCellFive_of_cells fun r s hrs hs =>
    localUniformizationCellAlgClosed_of_completeCase hc (h r s hrs (by omega))

/-- **Problem 11.9.6 gives the kernel K3** (Volume 9, Theorem 11.9.3, part 3, of the handbook, the "only if" direction). Let `p` be a prime. The theorem of Temkin (cited) and T7`^rc` in the cell 5 for `n = 4` give the kernel K3 for `n = 4`. -/
theorem localUniformizationNotCompleteFour_of_regularCenterPthRootStepCellFiveFour
    (htem : localUniformization_inseparable.{u}) (h5 : RegularCenterPthRootStepCellFiveFour.{u} p) :
    LocalUniformizationNotCompleteFour.{u} p := by
  intro r s hrs hr k K _ _ _ _ _ hK htr V _ _ hV h0 hrV _
  exact localUniformizationCellAlgClosed_of_regularCenterPthRootStepCellFive le_rfl htem h5 hrs
    (by omega) k K hK htr V hV h0 hrV

/-- **Problem 11.9.6 is the kernel K3** (Volume 9, Theorem 11.9.3, part 3, of the handbook). Let `p` be a prime. Assume the theorem of Temkin and the complete case of Knaf and Kuhlmann. Both are cited. Then T7`^rc` in the cell 5 for `n = 4` holds if and only if the kernel K3 for `n = 4` holds. -/
theorem regularCenterPthRootStepCellFiveFour_iff (htem : localUniformization_inseparable.{u})
    (hc : LocalUniformizationCompleteCase.{u} p) :
    RegularCenterPthRootStepCellFiveFour.{u} p ↔ LocalUniformizationNotCompleteFour.{u} p :=
  ⟨localUniformizationNotCompleteFour_of_regularCenterPthRootStepCellFiveFour htem,
    regularCenterPthRootStepCellFiveFour_of_completeCase hc⟩

end CellFive

/-! ### Problem 11.9.8: a good ring of `K₀` -/

section TowerBase

variable {p m : ℕ} [hp : Fact p.Prime]

/-- **The half of Target T3 on the property M gives Problem 11.9.8** (Volume 9, Section 11.9 of the handbook). Let `p` be a prime. Assume `Singularity.PropertyMWildCorankOne p m`. It is proved in Lean (`Singularity.T3Main.propertyMWildCorankOne_holds`). Then each field `K₀` of Problem 11.9.8 has a good ring. The pair `(K₀, V ∩ K₀)` is in the class with rational rank `m`, because `[F : K₀] < ∞`. So it has the property M (`Singularity.T7OpenProblems.hasPropertyM_of_propertyMWildCorankOne`), and the property M gives a good ring. The rational case is not used. -/
theorem goodRingTowerBase_of_propertyMWildCorankOne (h : PropertyMWildCorankOne.{u} p m) :
    GoodRingTowerBase.{u} p m := by
  intro k F _ _ _ _ _ hF htr V _ _ hV hres hr _ s _ N K₀ hK₀ _
  have : CharP K₀ p := charP_of_injective_algebraMap (algebraMap k K₀).injective p
  have : ExpChar K₀ p := ExpChar.prime hp.out
  have : IsPurelyInseparable K₀ F :=
    (isPurelyInseparable_iff_pow_mem K₀ p).2 fun x => ⟨N, ⟨⟨_, hK₀ x⟩, rfl⟩⟩
  have : FiniteDimensional K₀ F := finiteDimensional_of_isFunctionField hF K₀
  let _ := comapAlgebra (k := k) (V := V) K₀
  have : IsScalarTower k (V.comap (algebraMap K₀ F)) K₀ :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hK : IsInT7Class k (m + 1) (V.comap (algebraMap K₀ F)) :=
    (⟨hF, htr, hV, hres⟩ : IsInT7Class k (m + 1) V).comap_of_finiteDimensional rfl
  have hr₀ : rationalRank (V.comap (algebraMap K₀ F)) = m :=
    (T7ClassGeneral.rationalRank_comap_eq_of_finiteDimensional V).trans hr
  exact exists_goodRing_of_hasPropertyM hK hr₀ (hasPropertyM_of_propertyMWildCorankOne h hK hr₀)

/-- **Problem 11.9.8 and the form M of Target T7 give the half of Target T3 on the property M** (Volume 9, Proposition 11.8.5, part 3, of the handbook). Let `p` be a prime. Assume the rational case `Singularity.T3Assembly.RationalM p m` (proved in Lean, `Singularity.T3Main.t3Hypotheses_holds`), the theorem of Temkin (cited) and the form M of Target T7 (`Singularity.PropertyMPthRootStep p m`, proved in Lean, `Singularity.T7OpenProblems.propertyMPthRootStep_holds`). Then Problem 11.9.8 gives `Singularity.PropertyMWildCorankOne p m`. The tower of Temkin starts at a field `K₀` with a good ring. The good ring gives the property M of `K₀`, and the form M of Target T7 moves it up the tower to `F`. -/
theorem propertyMWildCorankOne_of_goodRingTowerBase (hM : T3Assembly.RationalM.{u} p m)
    (htem : localUniformization_inseparable.{u}) (hstep : PropertyMPthRootStep.{u} p m)
    (h : GoodRingTowerBase.{u} p m) : PropertyMWildCorankOne.{u} p m := by
  intro k F _ _ _ _ _ hF htr V _ _ hV hres hr hw
  have hVc : IsInT7Class k (m + 1) V := ⟨hF, htr, hV, hres⟩
  obtain ⟨N, K₀, hK₀, _, _, h₀, -, -⟩ := hVc.exists_pthRoot_tower htem ∅ (by simp)
  obtain ⟨A, x, t, hA⟩ := h k F hF htr V hV hres hr hw ∅ (by simp) N K₀ hK₀ h₀
  let _ := comapAlgebra (k := k) (V := V) K₀
  have : IsScalarTower k (V.comap (algebraMap K₀ F)) K₀ :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hK : IsInT7Class k (m + 1) (V.comap (algebraMap K₀ F)) := hVc.comap_of_finiteDimensional rfl
  have hr₀ : rationalRank (V.comap (algebraMap K₀ F)) = m :=
    (T7ClassGeneral.rationalRank_comap_eq_of_finiteDimensional V).trans hr
  exact hasPropertyM_of_propertyMPthRootStep hstep hVc hr
    ((exists_goodRing_iff_hasPropertyM hM hK hr₀).1 ⟨A, x, t, hA⟩)

/-- **Problem 11.9.8 is the half of Target T3 on the property M** (Volume 9, Section 11.9 and Proposition 11.8.5, part 3, of the handbook). Let `p` be a prime. Assume the rational case (proved in Lean), the theorem of Temkin (cited) and the form M of Target T7 (proved in Lean, `Singularity.T7OpenProblems.propertyMPthRootStep_holds`). Then Problem 11.9.8 holds if and only if `Singularity.PropertyMWildCorankOne p m` holds. -/
theorem goodRingTowerBase_iff (hM : T3Assembly.RationalM.{u} p m)
    (htem : localUniformization_inseparable.{u}) (hstep : PropertyMPthRootStep.{u} p m) :
    GoodRingTowerBase.{u} p m ↔ PropertyMWildCorankOne.{u} p m :=
  ⟨propertyMWildCorankOne_of_goodRingTowerBase hM htem hstep,
    goodRingTowerBase_of_propertyMWildCorankOne⟩

end TowerBase

/-! ### Problem 11.9.9: the step of case D -/

section StepDefect

variable {p m : ℕ} [hp : Fact p.Prime]

omit hp in
/-- **The form M of Target T7 gives the form for the wild fields.** The step needs no hypothesis on `p`. -/
theorem propertyMPthRootStepWild_of_propertyMPthRootStep (h : PropertyMPthRootStep.{u} p m) :
    PropertyMPthRootStepWild.{u} p m := by
  intro k K _ _ _ _ _ hK htr V _ _ hV hres hr _ hMV a ha L _ _ _ _ z hz hL W hW
  exact h k K hK htr V hV hres hr hMV a ha L z hz hL W hW

/-- **Problem 11.9.9 is the form M of Target T7 for the wild fields** (Volume 9, Theorem 11.8.7 of the handbook). Let `p` be a prime, and assume the rational case `Singularity.T3Assembly.RationalM p m` (proved in Lean, `Singularity.T3Main.t3Hypotheses_holds`). Then Problem 11.9.9 holds if and only if the form M of Target T7 holds for the wild fields. In case R the step keeps the property M (`Singularity.T7GoodRing.propertyMPthRootStepRamified`). In case D a good ring is the property M (`Singularity.T7OpenProblems.exists_goodRing_iff_hasPropertyM`). -/
theorem goodRingPthRootStepDefect_iff (hM : T3Assembly.RationalM.{u} p m) :
    GoodRingPthRootStepDefect.{u} p m ↔ PropertyMPthRootStepWild.{u} p m := by
  constructor
  · intro h k K _ _ _ _ _ hK htr V _ _ hV hres hr hw hMV a ha L _ _ _ _ z hz hL W hW
    let _ : Algebra k W :=
      ((algebraMap k L).codRestrict W (algebraMap_mem_of_comap_eq hW)).toAlgebra
    have : IsScalarTower k W L := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have hVc : IsInT7Class k (m + 1) V := ⟨hK, htr, hV, hres⟩
    obtain ⟨hWc, hrW⟩ := isInT7Class_of_pthRoot hVc hz hL hW
    by_cases hR : HasBestPthPowerApproximation p V a
    · exact T7GoodRing.propertyMPthRootStepRamified p m hM k K hK htr V hV hres hr hMV a ha hR
        L z hz hL W hW
    · exact (exists_goodRing_iff_hasPropertyM hM hWc (hrW.trans hr)).1
        (h k K hK htr V hV hres hr hw (exists_goodRing_of_hasPropertyM hVc hr hMV) a ha hR L z
          hz hL W hW)
  · intro h k K _ _ _ _ _ hK htr V _ _ hV hres hr hw hgood a ha _ L _ _ _ _ z hz hL W hW
    let _ : Algebra k W :=
      ((algebraMap k L).codRestrict W (algebraMap_mem_of_comap_eq hW)).toAlgebra
    have : IsScalarTower k W L := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have hVc : IsInT7Class k (m + 1) V := ⟨hK, htr, hV, hres⟩
    obtain ⟨hWc, hrW⟩ := isInT7Class_of_pthRoot hVc hz hL hW
    exact exists_goodRing_of_hasPropertyM hWc (hrW.trans hr)
      (h k K hK htr V hV hres hr hw ((exists_goodRing_iff_hasPropertyM hM hVc hr).1 hgood) a ha
        L z hz hL W hW)

/-- **Problem 11.9.9 and the rational case give the form M of Target T7 for the wild fields** (Volume 9, Theorem 11.8.7 of the handbook). Let `p` be a prime. Assume the rational case `Singularity.T3Assembly.RationalM p m` (proved in Lean, `Singularity.T3Main.t3Hypotheses_holds`) and Problem 11.9.9. Then the form M of Target T7 holds for the wild fields. -/
theorem propertyMPthRootStepWild_of_goodRingPthRootStepDefect (hM : T3Assembly.RationalM.{u} p m)
    (h : GoodRingPthRootStepDefect.{u} p m) : PropertyMPthRootStepWild.{u} p m :=
  (goodRingPthRootStepDefect_iff hM).1 h

/-- **The half of Target T3 on the property M gives Problem 11.9.9** (Volume 9, Section 11.9 of the handbook). Let `p` be a prime. Assume `Singularity.PropertyMWildCorankOne p m`. It is proved in Lean (`Singularity.T3Main.propertyMWildCorankOne_holds`). Then Problem 11.9.9 holds. After the step, the pair `(L, W)` is in the class with rational rank `m`. So it has the property M (`Singularity.T7OpenProblems.hasPropertyM_of_propertyMWildCorankOne`), and the property M gives a good ring. The rational case is not used. -/
theorem goodRingPthRootStepDefect_of_propertyMWildCorankOne (h : PropertyMWildCorankOne.{u} p m) :
    GoodRingPthRootStepDefect.{u} p m := by
  intro k K _ _ _ _ _ hK htr V _ _ hV hres hr _ _ a _ _ L _ _ _ _ z hz hL W hW
  let _ : Algebra k W :=
    ((algebraMap k L).codRestrict W (algebraMap_mem_of_comap_eq hW)).toAlgebra
  have : IsScalarTower k W L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨hWc, hrW⟩ := isInT7Class_of_pthRoot (⟨hK, htr, hV, hres⟩ : IsInT7Class k (m + 1) V) hz hL hW
  exact exists_goodRing_of_hasPropertyM hWc (hrW.trans hr)
    (hasPropertyM_of_propertyMWildCorankOne h hWc (hrW.trans hr))

/-- **Problem 11.9.8 holds** (Volume 9, Problem 11.9.8 of the handbook, solved by Theorem 7.14.1, part 1). Let `p` be a prime. Each field `K₀` of Problem 11.9.8 has a good ring. This is `goodRingTowerBase_of_propertyMWildCorankOne` with `Singularity.T3Main.propertyMWildCorankOne_holds`. -/
theorem goodRingTowerBase_holds : GoodRingTowerBase.{u} p m :=
  goodRingTowerBase_of_propertyMWildCorankOne (T3Main.propertyMWildCorankOne_holds p m)

/-- **Problem 11.9.9 holds** (Volume 9, Problem 11.9.9 of the handbook, solved by Theorem 7.14.1, part 1). Let `p` be a prime. A wild field with a good ring keeps a good ring across a step of case D. This is `goodRingPthRootStepDefect_of_propertyMWildCorankOne` with `Singularity.T3Main.propertyMWildCorankOne_holds`. -/
theorem goodRingPthRootStepDefect_holds : GoodRingPthRootStepDefect.{u} p m :=
  goodRingPthRootStepDefect_of_propertyMWildCorankOne (T3Main.propertyMWildCorankOne_holds p m)

end StepDefect

/-! ### The form M of Target T7 -/

section FormM

/-- **The step field has the property M** (Volume 9, Lemma 11.8.1, part 4, and Theorem 7.14.1, part 1, of the handbook). Let `(K, V)` be in the class with rational rank `r`, let `a ∈ K` not be a `p`-th power, let `L = K[z]` with `z ^ p = a`, and let `W` be a valuation subring of `L` over `V`. Then `L` has the property M for `W`. There is no hypothesis on `p` and none on `K`. If `p` is a prime, then `(L, W)` is in the class with rational rank `r` (`isInT7Class_of_pthRoot`), and each field of the class has the property M: Target T3 for the property M (`Singularity.T3Main.propertyMWildCorankOne_holds`) if no `r` values are independent modulo `p`, and Target T2 for the property M (`Singularity.T2Proof.propertyMTameCorankOne_holds`) if not. If `p = 0`, then `z ^ 0 = a` gives `a = 1 = 1 ^ 0`, so there is no such `a`. -/
theorem hasPropertyM_of_pow_eq {p r : ℕ} {k K L : Type u} [Field k] [IsAlgClosed k] [CharP k p]
    [Field K] [Algebra k K] (hK : IsFunctionField k K) (htr : Algebra.trdeg k K = (r + 1 : ℕ))
    {V : ValuationSubring K} [Algebra k V] [IsScalarTower k V K] (hV : ringKrullDim V = 1)
    (hres : Function.Surjective (algebraMap k (ResidueField V))) (hr : rationalRank V = r)
    {a : K} (ha : ∀ b : K, b ^ p ≠ a) [Field L] [Algebra K L] [Algebra k L]
    [IsScalarTower k K L] {z : L} (hz : z ^ p = algebraMap K L a)
    (hL : Algebra.adjoin K {z} = ⊤) {W : ValuationSubring L}
    (hW : W.comap (algebraMap K L) = V) : HasPropertyM k W := by
  rcases CharP.char_is_prime_or_zero k p with hp | rfl
  · have : Fact p.Prime := ⟨hp⟩
    let _ : Algebra k W :=
      ((algebraMap k L).codRestrict W (algebraMap_mem_of_comap_eq hW)).toAlgebra
    have : IsScalarTower k W L := IsScalarTower.of_algebraMap_eq fun _ => rfl
    obtain ⟨hWc, hrW⟩ :=
      isInT7Class_of_pthRoot (⟨hK, htr, hV, hres⟩ : IsInT7Class k (r + 1) V) hz hL hW
    exact hasPropertyM_of_propertyMWildCorankOne (T3Main.propertyMWildCorankOne_holds p r) hWc
      (hrW.trans hr)
  · rw [pow_zero, eq_comm, map_eq_one_iff _ (algebraMap K L).injective] at hz
    exact (ha 1 (by rw [pow_zero, hz])).elim

/-- **The form M of Target T7 holds** (Volume 9, Definition 11.8.2 of the handbook, solved by Theorem 7.14.1, part 1, with Theorem 5.1.1 for the tame fields). `Singularity.PropertyMPthRootStep p r` holds for each `p` and each `r`. The proof does not use that `K` has the property M (`hasPropertyM_of_pow_eq`). -/
theorem propertyMPthRootStep_holds (p r : ℕ) : PropertyMPthRootStep.{u} p r := by
  intro k K _ _ _ _ _ hK htr V _ _ hV hres hr _ a ha L _ _ _ _ z hz hL W hW
  exact hasPropertyM_of_pow_eq hK htr hV hres hr ha hz hL hW

/-- **The form M of Target T7 in case D holds** (Volume 9, Theorem 11.8.7, statement 2, and Problem 2.8.19 in the form M, of the handbook, solved by Theorem 7.14.1, part 1, with Theorem 5.1.1 for the tame fields). `Singularity.PropertyMPthRootStepDefect p r` holds for each `p` and each `r`. -/
theorem propertyMPthRootStepDefect_holds (p r : ℕ) : PropertyMPthRootStepDefect.{u} p r := by
  intro k K _ _ _ _ _ hK htr V _ _ hV hres hr _ a ha _ L _ _ _ _ z hz hL W hW
  exact hasPropertyM_of_pow_eq hK htr hV hres hr ha hz hL hW

/-- **The form M of Target T7 for the wild fields holds** (Volume 9, Definition 11.8.2 and Theorem 11.8.7 of the handbook, solved by Theorem 7.14.1, part 1). `Singularity.PropertyMPthRootStepWild p m` holds for each `p` and each `m`. -/
theorem propertyMPthRootStepWild_holds (p m : ℕ) : PropertyMPthRootStepWild.{u} p m := by
  intro k K _ _ _ _ _ hK htr V _ _ hV hres hr _ _ a ha L _ _ _ _ z hz hL W hW
  exact hasPropertyM_of_pow_eq hK htr hV hres hr ha hz hL hW

/-- **Problem 11.29.17 holds in the form M** (Volume 9, Problem 11.29.17 of the handbook, solved by Theorem 7.14.1, part 1, with Theorem 5.1.1 for the tame fields). Each obstructed step of case D keeps the property M: `Singularity.PropertyMObstructedStep p r` holds for each `p` and each `r`. The proof does not use that the step is obstructed, nor that `K` has the property M (`hasPropertyM_of_pow_eq`). By Proposition 3.50.7 the property M of `L` is the same as a good ring of `L` (`exists_goodRing_of_hasPropertyM`), the conclusion of the handbook. -/
theorem propertyMObstructedStep_holds (p r : ℕ) : PropertyMObstructedStep.{u} p r := by
  intro k K _ _ _ _ _ hK htr V _ _ hV hres hr _ a ha _ _ L _ _ _ _ z hz hL W hW
  exact hasPropertyM_of_pow_eq hK htr hV hres hr ha hz hL hW

end FormM

/-! ### The results above with no named hypothesis -/

section NoHypothesis

/-- **A good ring is the property M** (Volume 9, Proposition 3.50.7 and Lemma 3.50.6 of the handbook). This is `exists_goodRing_iff_hasPropertyM` with the rational case `Singularity.T3Assembly.RationalM`, proved in Lean as `Singularity.T3RankOneDefectless.rationalM_holds`. There is no named hypothesis. -/
theorem exists_goodRing_iff_hasPropertyM_holds {p m : ℕ} {k K : Type u} [Field k] [IsAlgClosed k]
    [CharP k p] [Field K] [Algebra k K] {V : ValuationSubring K} [Algebra k V]
    [IsScalarTower k V K] [Fact p.Prime] (hV : IsInT7Class k (m + 1) V)
    (hr : rationalRank V = m) :
    (∃ (A : Subalgebra k K) (x : Fin m → A) (t : A), IsGoodRing V A x t) ↔ HasPropertyM k V :=
  exists_goodRing_iff_hasPropertyM T3RankOneDefectless.rationalM_holds hV hr

section Tower

attribute [local instance] isScalarTower_intermediateField

/-- **The property M goes up a purely inseparable tower in the class** (Volume 9, Proposition 11.8.5, part 3, of the handbook). This is `hasPropertyM_of_propertyMPthRootStep` with the form M of Target T7, proved in Lean as `Singularity.T7OpenProblems.propertyMPthRootStep_holds`. There is no named hypothesis. -/
theorem hasPropertyM_of_propertyMPthRootStep_holds {p m : ℕ} [Fact p.Prime] {k F : Type u}
    [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F] {V : ValuationSubring F}
    [Algebra k V] [IsScalarTower k V F] (hV : IsInT7Class k (m + 1) V)
    (hr : rationalRank V = m) {K : Type u} [Field K] [Algebra k K] [Algebra K F]
    [IsScalarTower k K F] [FiniteDimensional K F] [IsPurelyInseparable K F]
    (h : HasPropertyM k (V.comap (algebraMap K F))) : HasPropertyM k V :=
  hasPropertyM_of_propertyMPthRootStep (propertyMPthRootStep_holds p m) hV hr h

end Tower

variable {p m : ℕ} [Fact p.Prime]

/-- **Problem 11.9.9 is the form M of Target T7 for the wild fields** (Volume 9, Theorem 11.8.7 of the handbook). This is `goodRingPthRootStepDefect_iff` with the rational case, proved in Lean as `Singularity.T3RankOneDefectless.rationalM_holds`. There is no named hypothesis. -/
theorem goodRingPthRootStepDefect_iff_holds :
    GoodRingPthRootStepDefect.{u} p m ↔ PropertyMPthRootStepWild.{u} p m :=
  goodRingPthRootStepDefect_iff T3RankOneDefectless.rationalM_holds

/-- **The ramified radical step keeps the property M** (Volume 9, Lemma 3.50.10 of the handbook for `ℓ = p`). This is `Singularity.T7GoodRing.propertyMRamifiedRadicalStep` with the rational case, proved in Lean as `Singularity.T3RankOneDefectless.rationalM_holds`. There is no named hypothesis. -/
theorem propertyMRamifiedRadicalStep_holds : PropertyMRamifiedRadicalStep.{u} p m :=
  T7GoodRing.propertyMRamifiedRadicalStep p m T3RankOneDefectless.rationalM_holds

/-- **Case R of the step of Target T7** (Volume 9, Proposition 11.8.3 of the handbook). This is `Singularity.T7GoodRing.propertyMPthRootStepRamified` with the rational case, proved in Lean as `Singularity.T3RankOneDefectless.rationalM_holds`. There is no named hypothesis. -/
theorem propertyMPthRootStepRamified_holds : PropertyMPthRootStepRamified.{u} p m :=
  T7GoodRing.propertyMPthRootStepRamified p m T3RankOneDefectless.rationalM_holds

/-- **The step of Target T7 is the step of case D** (Volume 9, Theorem 11.8.7 of the handbook). This is `Singularity.T7GoodRing.propertyMPthRootStep_iff_defect` with the rational case, proved in Lean as `Singularity.T3RankOneDefectless.rationalM_holds`. There is no named hypothesis. -/
theorem propertyMPthRootStep_iff_defect_holds :
    PropertyMPthRootStep.{u} p m ↔ PropertyMPthRootStepDefect.{u} p m :=
  T7GoodRing.propertyMPthRootStep_iff_defect p m T3RankOneDefectless.rationalM_holds

end NoHypothesis

end T7OpenProblems

end Singularity
