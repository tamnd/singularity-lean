/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Abhyankar.PerfectUniformization
import Singularity.Valuation.T8FiniteFundamental
import Singularity.Valuation.UniformizationCorollaries

/-!
# LU^iso, LU^reg and Fund_4 for rank 1 Abhyankar valuations

Target T8, milestone S16, issue #686, box K2 (`Fund_4`). This file formalizes the reductions of the research note "LU^reg: local uniformization that keeps the regular locus regular" (`plans/research-lureg.md`) that are formal in the language of models. The referee report on the note (`plans/referee-lureg.md`) finds Lemma 1.3, Theorem 3.8 and Theorem 3.10 correct. The results go into Section 12.18 of the handbook (Volume 9, "Finite sets of valuations"). The numbers here are the numbers of the note.

The models are the models of Zariski of `Singularity/Valuation/T8Statements.lean`: a model is a set of charts `Subalgebra k K`, and a valuation is a `ValuationSubring K`. The statements use the projective normal models of `Singularity/Valuation/T8FiniteFundamental.lean` (#930).

## Main definitions

* `CenterSpecializes V U C`: the center of `U` on the chart `C` is in the closure `Z(V)` of the center of `V`. Both valuations contain `C`, and the center of `V` on `C` is in the center of `U`.
* `HasLUIsoOn V M`, `HasLUIso k V`: `LU^iso` of Definition 1.2 of the note, in the language of models. There is a projective normal model `W` that dominates `M` with a regular center of `V`, such that `W → M` is an isomorphism over `M ∖ Z_M(V)`. The isomorphism is given valuation by valuation: each valuation whose center on `M` is not in `Z_M(V)` has the same local ring on `W`, as Section 5.1 of the note proposes.
* `IsRankOneAbhyankar k V`: `V` is an Abhyankar valuation of `K/k` of rank 1 (`dim V = 1`).
* `LUIsoRankOneAbhyankar`: Theorem 3.8 of the note. Each Abhyankar valuation of rank 1 of a function field over an algebraically closed field has `LU^iso`. The library does not prove it, so it is open here.

## Main results

* Lemma 1.3: `regularPreservingLU_of_hasLUIso` (`LU^iso` gives `LU^reg`, with `T8FiniteFundamental.RegularPreservingLU`), `hasLocalUniformization_of_regularPreservingLU` and `hasLocalUniformization_of_hasLUIso` (`LU^reg` gives local uniformization).
* `isRegularLocalRing_atPrime_of_le`: if `P ⊆ Q` are primes and `A_Q` is regular, then `A_P` is regular. This is the step "`Z_M(v) ⊆ Sing M`" of Lemma 1.3.
* `Simultaneous.union_of_le`: Proposition 3.6 of the research note on `Fund_4` for finitely many valuations, for a set of coarsenings that can be infinite.
* Theorem 3.10: `simultaneous_of_regularPreservingLU_of_le` (the form with `LU^reg`), `simultaneous_of_luIsoRankOneAbhyankar` (the form with Theorem 3.8), `simultaneous_of_luIsoRankOneAbhyankar_of_isAbhyankarValuation` (the member `v₀` is an Abhyankar valuation), `fundamentalOnProjective_of_luIsoRankOneAbhyankar` (`Fund_4` for each pair of projective normal models) and `hasSimultaneousLocalUniformization_of_luIsoRankOneAbhyankar` (`SimLU`, the fix of the referee report to the remark after Theorem 3.10).

## The choices

`HasLUIsoOn V M` asks for the same local ring on `W` only for the valuations `U`, and not for all points of `M ∖ Z_M(V)`. Each point of a model is the center of a valuation [ZS60, Chapter VI, Theorem 3], so this is the condition of Definition 1.2 at the level of local rings. It is all that Lemma 1.3 uses.

`CenterSpecializes V U C` asks that `V` contains `C`. If the closure `Z_M(V)` meets the chart `C`, then it contains the center of `V`, because `Z_M(V)` is irreducible and `C` is open. So the center of `V` is in `C`, that is `C ⊆ V`.

Theorem 3.8 is stated for an algebraically closed field `k` of any characteristic. The referee report (Section 10) notes that the proof does not use the characteristic.

## References

* The research note `plans/research-lureg.md`, Definition 1.2, Lemma 1.3, Theorem 3.8, Theorem 3.10 and Section 5.1, and its referee report `plans/referee-lureg.md`, Sections 1, 8, 9 and 10.
* The research note `plans/research-fund4-two.md`: Theorem 3.3, Proposition 3.6 and Theorem 3.14.
* The handbook, Volume 9, Section 12.18.
* [KK05] H. Knaf and F.-V. Kuhlmann, *Abhyankar places admit local uniformization in any characteristic*, Ann. Sci. ENS 38 (2005), Theorem 1.1.
* [ZS60] O. Zariski and P. Samuel, *Commutative algebra, Volume II*, 1960.
-/

universe u

namespace Singularity.T8LUReg

open T8Statements T8Reductions T8FiniteFundamental

/-! ### The statements -/

section Definitions

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-- The center of `U` on the chart `C` is in the closure `Z(V)` of the center of `V`: both `V` and `U` contain `C`, and the center `m_V ∩ C` of `V` is in the center `m_U ∩ C` of `U`. -/
def CenterSpecializes (V U : ValuationSubring K) (C : Subalgebra k K) : Prop :=
  ∃ (hV : ∀ c : C, (c : K) ∈ V) (hU : ∀ c : C, (c : K) ∈ U),
    valuationCenter V C hV ≤ valuationCenter U C hU

/-- **`LU^iso` of the valuation `V` over the model `M`** (Definition 1.2 of the note). There is a projective normal model `W` that dominates `M`, such that `V` has a regular center on `W`, and `W → M` is an isomorphism over `M ∖ Z_M(V)`: each valuation `U` with a center on a chart `C` of `M` that is not in `Z_M(V)` has a center on a chart `D` of `W` with the same local ring. -/
def HasLUIsoOn (V : ValuationSubring K) (M : Set (Subalgebra k K)) : Prop :=
  ∃ W : Set (Subalgebra k K), IsProjectiveNormalModel k W ∧ ModelDominates W M ∧
    HasRegularCenterOn V W ∧ ∀ U : ValuationSubring K, ∀ C ∈ M, (∀ c : C, (c : K) ∈ U) →
      ¬ CenterSpecializes V U C →
        ∃ D ∈ W, ∃ _ : ∀ d : D, (d : K) ∈ U, centerLocalRing U D = centerLocalRing U C

variable (k) in
/-- **`LU^iso`** (Definition 1.2 of the note): `HasLUIsoOn V M` for each projective normal model `M`. -/
def HasLUIso (V : ValuationSubring K) : Prop :=
  ∀ M : Set (Subalgebra k K), IsProjectiveNormalModel k M → HasLUIsoOn V M

variable (k) in
/-- The valuation `V` is an Abhyankar valuation of `K/k` of rank 1: the rational rank of `V` plus the transcendence degree of its residue field over `k` is `trdeg_k K`, and `dim V = 1`. The rational rank `r` and the residue transcendence degree `n - r` can take any values. The divisorial valuations are the case `r = 1`. -/
def IsRankOneAbhyankar (V : ValuationSubring K) : Prop :=
  ∃ (_ : Algebra k V) (_ : IsScalarTower k V K), IsAbhyankarValuation k V ∧ ringKrullDim V = 1

end Definitions

/-- **Theorem 3.8 of the note (`LU^iso` for Abhyankar valuations of rank 1).** Let `k` be algebraically closed, of any characteristic, and let `K` be a function field over `k`. Then each Abhyankar valuation of `K/k` of rank 1 has `LU^iso`. By Lemma 1.3 (`regularPreservingLU_of_hasLUIso`) it has `LU^reg`.

The note proves this with Lemmas 3.1 to 3.5 and Theorem 3.6. The referee report finds the proof correct. The proof uses blowups of ideals on models, normalization, the theorem of Zariski on the étale local ring [Stacks 00Q9] and [KK05, Theorems 3.1 and 3.4]. The library does not prove it, so it is open here. Lemma 3.1 is `Singularity.ValueSemigroupBasis.exists_basis_mem_valueSemigroup`, and Lemma 3.2 is `Singularity.ParametersPrescribedValues.exists_parameters_with_values`. -/
def LUIsoRankOneAbhyankar : Prop :=
  ∀ (k K : Type u) [Field k] [IsAlgClosed k] [Field K] [Algebra k K], IsFunctionField k K →
    ∀ V : ValuationSubring K, IsRankOneAbhyankar k V → HasLUIso k V

section Proofs

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-! ### Lemma 1.3: LU^iso gives LU^reg -/

/-- Let `P ⊆ Q` be prime ideals of `A`. If the local ring `A_Q` is regular, then the local ring `A_P` is regular. It is a localization of `A_Q`, and a localization of a regular local ring is regular (the theorem of Serre, `Singularity.Algebra.isRegularLocalRing_localization`). -/
theorem isRegularLocalRing_atPrime_of_le {A : Type*} [CommRing A] {P Q : Ideal A}
    [hP : P.IsPrime] [Q.IsPrime] (hPQ : P ≤ Q)
    (hreg : IsRegularLocalRing (Localization.AtPrime Q)) :
    IsRegularLocalRing (Localization.AtPrime P) := by
  have hdisj : Disjoint (Q.primeCompl : Set A) P := by
    rw [Set.disjoint_left]
    intro a ha haP
    exact ha (hPQ haP)
  have hP' := IsLocalization.isPrime_of_isPrime_disjoint Q.primeCompl
    (Localization.AtPrime Q) P hP hdisj
  have hcomap := IsLocalization.under_map_of_isPrime_disjoint Q.primeCompl
    (Localization.AtPrime Q) hP hdisj
  have h1 := Singularity.Algebra.isRegularLocalRing_localization
    (R := Localization.AtPrime Q) (P.map (algebraMap A (Localization.AtPrime Q)))
  exact isRegularLocalRing_atPrime_congr _ _ hcomap
    (isRegularLocalRing_atPrime_comap_of_localization _ _ h1)

/-- Let `C` be a chart of `M`, and let `U` have a regular center on `C`. If `V` has no regular center on `M`, then the center of `U` on `C` is not in `Z_M(V)`. Otherwise the local ring of `C` at the center of `V` is a localization of the local ring at the center of `U` (`isRegularLocalRing_atPrime_of_le`), so it is regular. This is the step "`Z_M(v) ⊆ Sing M`" of Lemma 1.3 of the note. -/
theorem not_centerSpecializes {V U : ValuationSubring K} {M : Set (Subalgebra k K)}
    {C : Subalgebra k K} (hC : C ∈ M) (hV : ¬ HasRegularCenterOn V M)
    (hU : ∀ c : C, (c : K) ∈ U)
    (hreg : IsRegularLocalRing (Localization.AtPrime (valuationCenter U C hU))) :
    ¬ CenterSpecializes V U C := by
  rintro ⟨hCV, _, hle⟩
  exact hV ⟨C, hC, hCV, isRegularLocalRing_atPrime_of_le hle hreg⟩

/-- **Lemma 1.3 of the note, over one model.** `LU^iso` for `V` over the projective normal model `M` gives `LU^reg` for `V` over `M`. If `V` has a regular center on `M`, take `W = M`. If not, take the model `W` of `LU^iso`. A valuation `U` with a regular center on `M` has its center outside `Z_M(V)` (`not_centerSpecializes`), so it has the same local ring on `W`. -/
theorem regularPreservingLUOn_of_hasLUIsoOn {V : ValuationSubring K}
    {M : Set (Subalgebra k K)} (hM : IsProjectiveNormalModel k M) (h : HasLUIsoOn V M) :
    RegularPreservingLUOn V M := by
  by_cases hVM : HasRegularCenterOn V M
  · exact ⟨M, hM, modelDominates_refl M, hVM, fun U hU => hU⟩
  · obtain ⟨W, hW, hWM, hVW, hiso⟩ := h
    refine ⟨W, hW, hWM, hVW, fun U hU => ?_⟩
    obtain ⟨C, hC, hCU, hreg⟩ := hU
    obtain ⟨D, hD, hDU, heq⟩ := hiso U C hC hCU (not_centerSpecializes hC hVM hCU hreg)
    exact ⟨D, hD, hDU, isRegularLocalRing_of_centerLocalRing_eq hCU hDU heq.symm hreg⟩

/-- **Lemma 1.3 of the note.** `LU^iso` gives `LU^reg` (`T8FiniteFundamental.RegularPreservingLU`). -/
theorem regularPreservingLU_of_hasLUIso {V : ValuationSubring K} (h : HasLUIso k V) :
    RegularPreservingLU k V := fun M hM => regularPreservingLUOn_of_hasLUIsoOn hM (h M hM)

/-- A valuation with `LU^reg` contains `k`. Apply `LU^reg` to a projective normal model: then `V` has a regular center on a model. -/
theorem algebraMap_mem_of_regularPreservingLU (hK : IsFunctionField k K) {V : ValuationSubring K}
    (h : RegularPreservingLU k V) (c : k) : algebraMap k K c ∈ V := by
  obtain ⟨M, hM, -⟩ := exists_isProjectiveNormalModel_above hK (N₀ := ∅) Set.finite_empty
    (fun _ => ⊥) (by simp)
  obtain ⟨W, -, -, hVW, -⟩ := h M hM
  exact algebraMap_mem_of_hasRegularCenterOn hVW c

/-- **Lemma 1.3 of the note, the second claim.** `LU^reg` gives local uniformization. `LU^reg` for `V` gives `Sim({V})` (Theorem 3.14 of the research note on `Fund_4`), and `Sim({V})` gives local uniformization (Theorem 3.3 of that note). -/
theorem hasLocalUniformization_of_regularPreservingLU (hK : IsFunctionField k K)
    {V : ValuationSubring K} (h : RegularPreservingLU k V) : HasLocalUniformization k V :=
  hasLocalUniformization_of_simultaneous hK (Set.mem_insert V ∅)
    (algebraMap_mem_of_regularPreservingLU hK h)
    ((simultaneous_empty (k := k) (K := K)).insert_of_regularPreservingLU h)

/-- **Lemma 1.3 of the note.** `LU^iso` gives local uniformization. -/
theorem hasLocalUniformization_of_hasLUIso (hK : IsFunctionField k K) {V : ValuationSubring K}
    (h : HasLUIso k V) : HasLocalUniformization k V :=
  hasLocalUniformization_of_regularPreservingLU hK (regularPreservingLU_of_hasLUIso h)

/-- An Abhyankar valuation of rank 1 contains `k`, because `V` is a `k`-algebra and the map `k → K` goes through `V`. -/
theorem algebraMap_mem_of_isRankOneAbhyankar {V : ValuationSubring K}
    (h : IsRankOneAbhyankar k V) (c : k) : algebraMap k K c ∈ V := by
  obtain ⟨_, _, -, -⟩ := h
  rw [IsScalarTower.algebraMap_apply k V K]
  exact (algebraMap k V c).2

/-! ### Theorem 3.10: Sim for one valuation with LU, finitely many rank 1 Abhyankar valuations and coarsenings -/

/-- **Proposition 3.6 of the research note on `Fund_4`, for a set of coarsenings.** Let each member `U` of `N₂` contain a member `V` of `N₀` that contains `k`. Then `Sim(N₀)` gives `Sim(N₀ ∪ N₂)`. The set `N₂` can be infinite. On the output `W` of `Sim(N₀)`, the valuation `V` has a regular center, so `U` has one too (`T8FiniteFundamental.hasRegularCenterOn_of_le`). -/
theorem Simultaneous.union_of_le {N₀ N₂ : Set (ValuationSubring K)} (h : Simultaneous k N₀)
    (hN₂ : ∀ U ∈ N₂, ∃ V ∈ N₀, (∀ c : k, algebraMap k K c ∈ V) ∧ V ≤ U) :
    Simultaneous k (N₀ ∪ N₂) := by
  intro M hM
  obtain ⟨W, hW, hWM, hreg⟩ := h M hM
  refine ⟨W, hW, hWM, fun U hU hUM => ?_⟩
  rcases hU with hU | hU
  · exact hreg U hU hUM
  · obtain ⟨V, hV, hk, hle⟩ := hN₂ U hU
    exact hasRegularCenterOn_of_le hle (hreg V hV (hM.1.2.2.1 V hk))

/-- **Theorem 3.10 of the note, the form with `LU^reg`.** Let `v₀` have local uniformization, let each member of the finite set `N₁` have `LU^reg`, and let each member of `N₂` be a coarsening of a member of `{v₀} ∪ N₁`. Then `Sim({v₀} ∪ N₁ ∪ N₂)` holds. Theorem 3.14 of the research note on `Fund_4` (`T8FiniteFundamental.simultaneous_of_regularPreservingLU`) gives `Sim({v₀} ∪ N₁)`, and its Proposition 3.6 (`Simultaneous.union_of_le`) adds the coarsenings. -/
theorem simultaneous_of_regularPreservingLU_of_le (hK : IsFunctionField k K)
    {v₀ : ValuationSubring K} {N₁ N₂ : Set (ValuationSubring K)}
    (h₀ : HasLocalUniformization k v₀) (hN₁ : N₁.Finite)
    (hreg : ∀ V ∈ N₁, RegularPreservingLU k V) (hN₂ : ∀ U ∈ N₂, ∃ V ∈ insert v₀ N₁, V ≤ U) :
    Simultaneous k (insert v₀ N₁ ∪ N₂) := by
  refine Simultaneous.union_of_le (simultaneous_of_regularPreservingLU h₀ hN₁ hreg) fun U hU => ?_
  obtain ⟨V, hV, hle⟩ := hN₂ U hU
  refine ⟨V, hV, ?_, hle⟩
  rcases hV with rfl | hV
  · exact algebraMap_mem_of_hasLocalUniformization h₀
  · exact algebraMap_mem_of_regularPreservingLU hK (hreg V hV)

/-- **Theorem 3.10 of the note.** Assume Theorem 3.8 (`LUIsoRankOneAbhyankar`), and let `k` be algebraically closed. Let `v₀` have local uniformization, let `N₁` be a finite set of Abhyankar valuations of rank 1 (of any rational rank and any residue transcendence degree), and let each member of `N₂` be a coarsening of a member of `{v₀} ∪ N₁`. Then `Sim({v₀} ∪ N₁ ∪ N₂)` holds. The members of `N₁` have `LU^iso` by Theorem 3.8, so they have `LU^reg` by Lemma 1.3. -/
theorem simultaneous_of_luIsoRankOneAbhyankar (h38 : LUIsoRankOneAbhyankar.{u}) [IsAlgClosed k]
    (hK : IsFunctionField k K) {v₀ : ValuationSubring K} {N₁ N₂ : Set (ValuationSubring K)}
    (h₀ : HasLocalUniformization k v₀) (hN₁ : N₁.Finite)
    (hA : ∀ V ∈ N₁, IsRankOneAbhyankar k V) (hN₂ : ∀ U ∈ N₂, ∃ V ∈ insert v₀ N₁, V ≤ U) :
    Simultaneous k (insert v₀ N₁ ∪ N₂) :=
  simultaneous_of_regularPreservingLU_of_le hK h₀ hN₁
    (fun V hV => regularPreservingLU_of_hasLUIso (h38 k K hK V (hA V hV))) hN₂

/-- **Theorem 3.10 of the note, with an Abhyankar valuation `v₀`.** Assume Theorem 3.8 (`LUIsoRankOneAbhyankar`), and let `k` be algebraically closed. The theorem of Knaf and Kuhlmann (`localUniformization_abhyankar`, [KK05, Theorem 1.1]) is not a hypothesis: the library proves it (`Singularity.localUniformization_abhyankar_holds`). Let `v₀` be an Abhyankar valuation of any rank. Then the conclusion of `simultaneous_of_luIsoRankOneAbhyankar` holds. The field `k` is perfect, so `v₀` has local uniformization (`Singularity.hasLocalUniformization_of_isAbhyankarValuation_of_perfectField`). -/
theorem simultaneous_of_luIsoRankOneAbhyankar_of_isAbhyankarValuation
    (h38 : LUIsoRankOneAbhyankar.{u}) [IsAlgClosed k]
    (hK : IsFunctionField k K) {v₀ : ValuationSubring K} [Algebra k v₀] [IsScalarTower k v₀ K]
    (hv₀ : IsAbhyankarValuation k v₀) {N₁ N₂ : Set (ValuationSubring K)} (hN₁ : N₁.Finite)
    (hA : ∀ V ∈ N₁, IsRankOneAbhyankar k V) (hN₂ : ∀ U ∈ N₂, ∃ V ∈ insert v₀ N₁, V ≤ U) :
    Simultaneous k (insert v₀ N₁ ∪ N₂) :=
  simultaneous_of_luIsoRankOneAbhyankar h38 hK
    (hasLocalUniformization_of_isAbhyankarValuation_of_perfectField
      localUniformization_abhyankar_holds hK v₀ hv₀)
    hN₁ hA hN₂

/-- **Theorem 3.10 of the note, the consequence for `Fund_4`.** Under the hypotheses of `simultaneous_of_luIsoRankOneAbhyankar`, `Fund_4(N₀)` holds for `N₀ = {v₀} ∪ N₁ ∪ N₂` and each pair of projective normal models (Theorem 3.3 of the research note on `Fund_4`, `T8FiniteFundamental.fundamentalOnProjective_of_simultaneous`). It holds for each smaller set too (`T8FiniteFundamental.FundamentalOnProjective.mono`). -/
theorem fundamentalOnProjective_of_luIsoRankOneAbhyankar (h38 : LUIsoRankOneAbhyankar.{u})
    [IsAlgClosed k] (hK : IsFunctionField k K) {v₀ : ValuationSubring K}
    {N₁ N₂ : Set (ValuationSubring K)} (h₀ : HasLocalUniformization k v₀) (hN₁ : N₁.Finite)
    (hA : ∀ V ∈ N₁, IsRankOneAbhyankar k V) (hN₂ : ∀ U ∈ N₂, ∃ V ∈ insert v₀ N₁, V ≤ U)
    {M₀ M₁ : Set (Subalgebra k K)} (hM₀ : IsProjectiveNormalModel k M₀)
    (hM₁ : IsProjectiveNormalModel k M₁) :
    FundamentalOnProjective M₀ M₁ (insert v₀ N₁ ∪ N₂) :=
  fundamentalOnProjective_of_simultaneous
    (simultaneous_of_luIsoRankOneAbhyankar h38 hK h₀ hN₁ hA hN₂) hM₀ hM₁

/-- **Theorem 3.10 of the note, the consequence for `SimLU`.** Under the hypotheses of `simultaneous_of_luIsoRankOneAbhyankar`, with `N₂` finite and with Lemma 3.2 of the research note on `Fund_4` (`T8FiniteFundamental.CommonAffineChart`), `SimLU({v₀} ∪ N₁ ∪ N₂)` holds. This is the fix of the referee report (Section 9) to the remark after Theorem 3.10: `Sim(N₀)` gives `SimLU(N₀)` for finite `N₀` (`T8FiniteFundamental.hasSimultaneousLocalUniformization_of_simultaneous`). -/
theorem hasSimultaneousLocalUniformization_of_luIsoRankOneAbhyankar
    (h38 : LUIsoRankOneAbhyankar.{u}) [IsAlgClosed k] (hK : IsFunctionField k K)
    (hC : CommonAffineChart k K) {v₀ : ValuationSubring K} {N₁ N₂ : Set (ValuationSubring K)}
    (h₀ : HasLocalUniformization k v₀) (hN₁ : N₁.Finite) (hN₂f : N₂.Finite)
    (hA : ∀ V ∈ N₁, IsRankOneAbhyankar k V) (hN₂ : ∀ U ∈ N₂, ∃ V ∈ insert v₀ N₁, V ≤ U) :
    HasSimultaneousLocalUniformization k (insert v₀ N₁ ∪ N₂) := by
  have hk₁ : ∀ V ∈ insert v₀ N₁, ∀ c : k, algebraMap k K c ∈ V := by
    rintro V (rfl | hV) c
    · exact algebraMap_mem_of_hasLocalUniformization h₀ c
    · exact algebraMap_mem_of_isRankOneAbhyankar (hA V hV) c
  refine hasSimultaneousLocalUniformization_of_simultaneous hK hC ((hN₁.insert v₀).union hN₂f)
    ?_ (simultaneous_of_luIsoRankOneAbhyankar h38 hK h₀ hN₁ hA hN₂)
  rintro U (hU | hU) c
  · exact hk₁ U hU c
  · obtain ⟨V, hV, hle⟩ := hN₂ U hU
    exact hle (hk₁ V hV c)

end Proofs

end Singularity.T8LUReg
