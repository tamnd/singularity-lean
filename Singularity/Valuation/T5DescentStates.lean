/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5ValueAscent
import Singularity.Valuation.T9Rules
import Singularity.Valuation.T1HenselizationDense

/-!
# The descent of states from the henselization, for Target T5

This file is a step to Target T5 of the milestone S13 (issue #678). It formalizes the parts of Sections 9.85 and 9.86 of the handbook (Volume 9) on the descent of states from finite extensions of `F` inside the henselization `F^h` to `F`: Lemma 9.85.23, Corollary 9.85.24, Question 9.85.25, Remark 9.85.26, Definition 9.86.1, Lemma 9.86.2, Theorem 9.86.3, Corollary 9.86.4, items 1 to 3, and Proposition 9.86.6.

## The setting

The fields are `k ⊆ F ⊆ Ω`, and `W` is a valuation subring of `Ω`. The valuation of `F` is `V = W.comap (algebraMap F Ω)`. The henselization of `F` is the field `Singularity.henselizationOver W` of `Singularity/Valuation/T1Henselization.lean`. A field `G` with `F ⊆ G ⊆ Ω` has the valuation `W.comap (algebraMap G Ω)`, and its states are pairs `(R, D)` with `R` a `k`-subalgebra of `G`.

## Main definitions

* `Solves`: a state `(S, D_S)` of `F` solves the problem `(A_0, D_0, Σ)` of `F`. It is later than `(A_0, D_0)`, the elements of `Σ` are monomials of `(S, D_S)`, and `Σ` is totally ordered by divisibility in `S`.
* `SolvesIn`: a state `(R, D)` of a field `G ⊇ F` solves the problem `(A_0, D_0, Σ)` of `F`. The ring `A_0` maps into `R`, the elements of `D_0` and of `Σ` are monomials of `(R, D)`, and `Σ` is totally ordered by divisibility in `R`.
* `henselExt`: the set `Ext(F)` of the intermediate fields `G` of `Ω/F` that are finite over `F` and lie in `F^h`.
* `HasPropertyMIn`: `F` has a state, and each problem of `F` is solved by a state of some field of a family `𝒢`.
* `HasPropertyMh`: the property M^h of Definition 9.85.13, that is `HasPropertyMIn` for the family `Ext(F)`.
* `StateDescent`: the descent of states SD(`G/F`) of Definition 14.17.13. Each problem of `F` that is solved by a state of `G` is solved by a state of `F`.
* `QuestionAt` and `DescentFromHenselization`: Question 9.85.25 at one field, and for all valued function fields of rank one with the residue field `k`.
* `etaleRing H G`: the ring `R'_G = H ∩ G` of Lemma 3.45.7, part 4, for a `k`-subalgebra `H` of `Ω` in the place of `S^h`. `paramsIn` is the set `D_S` as a set of elements of `R'_G`.
* `IsDescendableBy`: Definition 9.86.1. The state `(R, D)` of `G` is `F`-descendable by `(S, D_S)`: `R ⊆ H`, and each `d ∈ D` is `u y` with `u` a unit of `H` and `y` a monomial of `(S, D_S)`.
* `IsHenselizationOfStates hens`: the map `S ↦ S^h = hens S` has the properties of the henselization of a state that the proofs use (Lemma 3.45.7, parts 1 and 4, Step 3 of its proof, and Steps 1 and 3 of the proof of Lemma 3.45.8).
* `IsDescendable`: Definition 9.86.1. The state is `F`-descendable by some state of `F`.

## Main results

* `isMonomial_of_isMonomial_etaleRing` and `solves_of_etale`: Lemma 9.85.23 (the descent of étale states). If `H ∩ F = S`, a monomial of `(R'_G, D_S)` that lies in `F` is a monomial of `(S, D_S)`, and a problem of `F` that `(R'_G, D_S)` solves is solved by `(S, D_S)`.
* `hasPropertyM_iff_etale`: Corollary 9.85.24. If `F` has a state, then M(`F`) holds if and only if the étale form of M^h(`F`) holds.
* `isDescendableBy_iff` and `isDescendableBy_iff_isLaterState`: Lemma 9.86.2. The state `(R, D)` is `F`-descendable by `(S, D_S)` if and only if `(R'_G, D_S)` is later than `(R, D)`.
* `solves_of_isDescendableBy`: Theorem 9.86.3, part 1. A descendable state that solves a problem of `F` gives the solving state `(S, D_S)` of `F`.
* `exists_isDescendableBy`: Theorem 9.86.3, part 2. Under M(`F`), each state of each `G` in `F^h` is `F`-descendable by a state of `F` later than a given state.
* `hasPropertyM_iff_forall_isDescendable` and `hasPropertyM_iff_exists_isDescendable`: Corollary 9.86.4, the equivalence of items 1, 2 and 3, under M^h(`F`) and the hypothesis that `F^h/F` is immediate.
* `hasPropertyM_iff_forall_stateDescent`: Proposition 9.86.6 in its family form. If each problem of `F` is solved by a state of a field of the family `𝒢`, then M(`F`) holds if and only if SD(`G/F`) holds for each `G ∈ 𝒢`. `hasPropertyM_iff_forall_stateDescent_of_hasPropertyMh` is part 1.
* `stateDescent_of_forall_isDescendable`: the remark after Proposition 9.86.6. SD(`G/F`) holds if each state of `G` that solves a problem of `F` is `F`-descendable.
* `hasPropertyMIn_singleton_of_hasPropertyM` and `hasPropertyMh_of_hasPropertyM`: Remark 9.85.26, item 1. If `F` has a state and M(`G`) holds for some `G ∈ Ext(F)`, then M^h(`F`) holds. `hasPropertyM_of_questionAt` is its consequence: a positive answer to Question 9.85.25 for `F` gives M(`F`) from M(`G`) (Question 3.59.15 for `G/F`).
* `questionAt_iff_hasPropertyM`: Remark 9.85.26, item 2. If M^h(`F`) holds, then Question 9.85.25 for `F` is equivalent to M(`F`). At `F = F_ex` the hypothesis M^h(`F_ex`) is Corollary 9.85.15.
* `exists_valuation_sub_lt_of_rankOne`: in rank one, `F^h/F` is immediate in the form that the proof of Theorem 9.86.3, part 2, uses.

## The choices

The henselization `S^h` of a state `S` of `F` is not in Lean, and the henselization of a local ring is not in Mathlib. The file takes it as a map `hens` from the `k`-subalgebras of `F` to the `k`-subalgebras of `Ω`, with the structure `IsHenselizationOfStates`. Its four fields are the facts of Section 3.45 that the handbook uses:

* `map_mem`: `S ⊆ S^h`;
* `mem_of_map_mem`: `S^h ∩ F = S` for a state `S` (Lemma 3.45.7, part 4, for the extension `F` of `F`, since a regular local ring is normal);
* `inv_mem`: an element of `S^h` of value `1` is a unit of `S^h`, since the map `S^h → 𝒪_{F^h}` is local (Step 3 of the proof of Lemma 3.45.7);
* `cofinal`: for a finite set `Z ⊆ 𝒪_{F^h}` there is a finite set `T ⊆ 𝒪_F` such that `Z ⊆ S^h` for each state `S` of `F` with `T ⊆ S` (Steps 1 and 3 of the proof of Lemma 3.45.8 and Lemma 3.45.7, part 1). A local ring `S` dominated by `V` contains `T` if and only if it contains the localization `S_1` of `k[T]` at its center, so this is the form of the handbook.

Lemma 9.85.23, Lemma 9.86.2 and Theorem 9.86.3, part 1, take any `k`-subalgebra `H` of `Ω` in the place of `S^h`, with the hypotheses `S ⊆ H` and `H ∩ F ⊆ S`. The ring `R'_G` is `H ∩ G` (Lemma 3.45.7, part 4). The file does not prove that `(R'_G, D_S)` is a state (Lemma 3.45.7, parts 2 and 5). Lemma 9.85.23 does not need it, and Lemma 9.86.2 takes it as a hypothesis in its second form.

A problem `(A_0, D_0, Σ)` of `F` is given by a state `(A_0, D_0)` of `F` and a finite set `Σ` of nonzero elements of `F`. The name `Σ` is a keyword of Lean, so the code uses `P`. A unit `u` of `S^h` is an element `u ≠ 0` of `Ω` with `u ∈ H` and `u⁻¹ ∈ H`.

Theorem 9.86.3, part 2, uses that `F^h/F` is immediate: for `z ∈ G` with `z ≠ 0` there is `c ∈ F` with `v(z - c) < v(z)`. The theorem takes this as the hypothesis `himm`. In rank one it holds, by the density of `F` in `F^h` (`exists_valuation_sub_lt_of_rankOne`).

## What is not proved

* The henselization `S^h` of a state and the facts of `IsHenselizationOfStates` are not in Lean. The ring `R'_G` is not shown to be a state (Lemma 3.45.7, parts 2 and 5).
* Corollary 9.86.4, items 4 and 5, and the special states of Theorem 9.85.14 at `F_ex` are not in Lean. Proposition 9.86.6, part 2, is the family form for the family `{G_n : n ≥ 2}`, with the hypothesis that each problem of `F_ex` is solved by a state of some `G_n` (Corollary 9.85.15, proved in `Singularity.T5DenseTower` from named hypotheses on the tower).
* `questionAt_iff_hasPropertyM` takes M^h(`F`) as a hypothesis. At `F_ex` the file `Singularity/Valuation/T5DenseTower.lean` proves it (Corollary 9.85.15) from the named hypotheses `IsFexTower` on the tower `F(r_n)`.
* Proposition 9.86.8 is not in Lean. The affine models, the condition (Iso) and the rings `𝒪(A', I', ν')` of Theorem 14.15.6 are not in Lean. Its last step, the descent from `T` with `T ∩ F = B_𝔠`, is `solves_of_isDescendableBy` with `H = T`.
* Question 9.85.25 is open. `DescentFromHenselization` is a definition of a proposition, not an axiom, and no theorem of the library assumes it.

## References

* The handbook, Volume 9, Sections 9.85 and 9.86, Section 3.45 (Lemmas 3.45.7 and 3.45.8), and Definition 14.17.13.
-/

namespace Singularity

namespace T5DescentStates

open T9Rules T5ValueAscent T2MonomialTransform

universe u

variable {k F Ω : Type*} [Field k] [Field F] [Field Ω] [Algebra k F] [Algebra F Ω] [Algebra k Ω]
  [IsScalarTower k F Ω]

/-- The tower `k ⊆ G ⊆ Ω` for an intermediate field `G` of `Ω/F`. -/
instance isScalarTower_intermediateField (G : IntermediateField F Ω) : IsScalarTower k G Ω :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

/-! ### Problems and their solutions -/

section Problems

/-- **A state of `F` solves a problem of `F`.** The state `(S, D_S)` is later than `(A_0, D_0)`, the elements of `P` are monomials of `(S, D_S)`, and `P` is totally ordered by divisibility in `S`. -/
def Solves (V : ValuationSubring F) {A₀ : Subalgebra k F} (D₀ : Finset A₀) (P : Finset F)
    (S : Subalgebra k F) (DS : Finset S) : Prop :=
  IsLaterState V A₀ D₀ S DS ∧ (∀ s ∈ P, IsMonomial S DS s) ∧ IsTotallyOrderedByDivisibility S P

/-- **A state of `G` solves a problem of `F`** (Volume 9, the Setting of Section 9.86 of the handbook). The pair `(R, D)` is a state of `G`, the ring `A_0` maps into `R`, the elements of `D_0` and of `P` are monomials of `(R, D)`, and `P` is totally ordered by divisibility in `R`. -/
def SolvesIn (W : ValuationSubring Ω) (G : IntermediateField F Ω) {A₀ : Subalgebra k F}
    (D₀ : Finset A₀) (P : Finset F) (R : Subalgebra k G) (D : Finset R) : Prop :=
  IsState (W.comap (algebraMap G Ω)) R D ∧ (∀ a ∈ A₀, algebraMap F G a ∈ R) ∧
    (∀ x ∈ D₀, IsMonomial R D (algebraMap F G (x : F))) ∧
    (∀ s ∈ P, IsMonomial R D (algebraMap F G s)) ∧
    ∀ s ∈ P, ∀ s' ∈ P, DividesIn R (algebraMap F G s) (algebraMap F G s') ∨
      DividesIn R (algebraMap F G s') (algebraMap F G s)

/-- **The property M in the language of problems.** M(`F`) says that `F` has a state and that each problem of `F` is solved by a state of `F`. -/
theorem hasPropertyM_iff {V : ValuationSubring F} :
    HasPropertyM k V ↔ (∃ (A : Subalgebra k F) (D : Finset A), IsState V A D) ∧
      ∀ (A₀ : Subalgebra k F) (D₀ : Finset A₀), IsState V A₀ D₀ → ∀ P : Finset F,
        (∀ s ∈ P, s ≠ 0) → ∃ (S : Subalgebra k F) (DS : Finset S), Solves V D₀ P S DS :=
  Iff.rfl

variable (F) in
/-- **The set `Ext(F)`** (Volume 9, the Setting of Section 9.86 of the handbook). The intermediate fields `G` of `Ω/F` that are finite over `F` and lie in the henselization `F^h`. -/
def henselExt (W : ValuationSubring Ω) : Set (IntermediateField F Ω) :=
  {G | FiniteDimensional F G ∧ G ≤ henselizationOver (F := F) W}

variable (k) in
/-- **The property M relative to a family of fields.** The field `F` has a state, and each problem of `F` is solved by a state of some field `G ∈ 𝒢`. -/
def HasPropertyMIn (W : ValuationSubring Ω) (𝒢 : Set (IntermediateField F Ω)) : Prop :=
  (∃ (A : Subalgebra k F) (D : Finset A), IsState (W.comap (algebraMap F Ω)) A D) ∧
    ∀ (A₀ : Subalgebra k F) (D₀ : Finset A₀), IsState (W.comap (algebraMap F Ω)) A₀ D₀ →
      ∀ P : Finset F, (∀ s ∈ P, s ≠ 0) → ∃ G ∈ 𝒢, ∃ (R : Subalgebra k G) (D : Finset R),
        SolvesIn W G D₀ P R D

variable (k F) in
/-- **The property M^h** (Volume 9, Definition 9.85.13 of the handbook). The field `F` has a state, and each problem of `F` is solved by a state of some field `G ∈ Ext(F)`. The handbook defines it for rank one. -/
def HasPropertyMh (W : ValuationSubring Ω) : Prop :=
  HasPropertyMIn k W (henselExt F W)

variable (k) in
/-- **The descent of states SD(`G/F`)** (Volume 9, Definition 14.17.13 of the handbook, in the form of Section 9.86). Each problem of `F` that is solved by a state of `G` is solved by a state of `F`. -/
def StateDescent (W : ValuationSubring Ω) (G : IntermediateField F Ω) : Prop :=
  ∀ (A₀ : Subalgebra k F) (D₀ : Finset A₀), IsState (W.comap (algebraMap F Ω)) A₀ D₀ →
    ∀ P : Finset F, (∀ s ∈ P, s ≠ 0) →
      (∃ (R : Subalgebra k G) (D : Finset R), SolvesIn W G D₀ P R D) →
        ∃ (S : Subalgebra k F) (DS : Finset S), Solves (W.comap (algebraMap F Ω)) D₀ P S DS

/-- The relative property M is monotone in the family. -/
theorem HasPropertyMIn.mono {W : ValuationSubring Ω} {𝒢 𝒢' : Set (IntermediateField F Ω)}
    (h : HasPropertyMIn k W 𝒢) (h𝒢 : 𝒢 ⊆ 𝒢') : HasPropertyMIn k W 𝒢' := by
  refine ⟨h.1, fun A₀ D₀ hA₀ P hP => ?_⟩
  obtain ⟨G, hG, R, D, hRD⟩ := h.2 A₀ D₀ hA₀ P hP
  exact ⟨G, h𝒢 hG, R, D, hRD⟩

/-- **Proposition 9.86.6, the family form** (Volume 9 of the handbook). Let each problem of `F` be solved by a state of some field of the family `𝒢`, and let `F` have a state. Then M(`F`) holds if and only if SD(`G/F`) holds for each `G ∈ 𝒢`. -/
theorem hasPropertyM_iff_forall_stateDescent {W : ValuationSubring Ω}
    {𝒢 : Set (IntermediateField F Ω)} (h : HasPropertyMIn k W 𝒢) :
    HasPropertyM k (W.comap (algebraMap F Ω)) ↔ ∀ G ∈ 𝒢, StateDescent k W G := by
  constructor
  · intro hM G _ A₀ D₀ hA₀ P hP _
    exact hM.2 A₀ D₀ hA₀ P hP
  · intro hSD
    refine ⟨h.1, fun A₀ D₀ hA₀ P hP => ?_⟩
    obtain ⟨G, hG, R, D, hRD⟩ := h.2 A₀ D₀ hA₀ P hP
    exact hSD G hG A₀ D₀ hA₀ P hP ⟨R, D, hRD⟩

/-- **Proposition 9.86.6, part 1** (Volume 9 of the handbook). If M^h(`F`) holds, then M(`F`) holds if and only if SD(`G/F`) holds for each `G ∈ Ext(F)`. -/
theorem hasPropertyM_iff_forall_stateDescent_of_hasPropertyMh {W : ValuationSubring Ω}
    (h : HasPropertyMh k F W) :
    HasPropertyM k (W.comap (algebraMap F Ω)) ↔ ∀ G ∈ henselExt F W, StateDescent k W G :=
  hasPropertyM_iff_forall_stateDescent h

end Problems

/-! ### Question 9.85.25 -/

section Question

variable (k F) in
/-- **Question 9.85.25 at the field `F`** (Volume 9 of the handbook). Does M^h(`F`) imply M(`F`)? -/
def QuestionAt (W : ValuationSubring Ω) : Prop :=
  HasPropertyMh k F W → HasPropertyM k (W.comap (algebraMap F Ω))

/-- **Remark 9.85.26, item 2** (Volume 9 of the handbook). If M^h(`F`) holds, then a positive answer to Question 9.85.25 at `F` is equivalent to M(`F`). At `F = F_ex` the hypothesis is Corollary 9.85.15. -/
theorem questionAt_iff_hasPropertyM {W : ValuationSubring Ω} (h : HasPropertyMh k F W) :
    QuestionAt k F W ↔ HasPropertyM k (W.comap (algebraMap F Ω)) :=
  ⟨fun hQ => hQ h, fun hM _ => hM⟩

/-- **Question 9.85.25** (Volume 9 of the handbook). Let `k` be algebraically closed of characteristic `p`, let `F` be a function field over `k`, and let `Ω` be an algebraically closed field, algebraic over `F`, with a valuation subring `W`. Let the valuation `V = W ∩ F` be trivial on `k`, of rank one, with the residue field `k`. Does M^h(`F`) imply M(`F`)?

This is a definition of a proposition, not an axiom. It is open, and no theorem of the library assumes it. -/
def DescentFromHenselization (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (W : ValuationSubring Ω), IsFunctionField k F →
      (∀ a : k, algebraMap k F a ∈ W.comap (algebraMap F Ω)) →
      ringKrullDim (W.comap (algebraMap F Ω)) = 1 →
      (∀ y ∈ W.comap (algebraMap F Ω), ∃ c : k,
        (W.comap (algebraMap F Ω)).valuation (y - algebraMap k F c) < 1) →
      QuestionAt k F W

end Question

/-! ### The ring `R'_G` and the descent of étale states -/

section Etale

variable {H : Subalgebra k Ω} {S : Subalgebra k F} {DS : Finset S}

/-- **The ring `R'_G = H ∩ G`** (Volume 9, Lemma 3.45.7, part 4, of the handbook, with `H` in the place of `S^h`). -/
def etaleRing (H : Subalgebra k Ω) (G : IntermediateField F Ω) : Subalgebra k G :=
  Subalgebra.comap (IsScalarTower.toAlgHom k G Ω) H

theorem mem_etaleRing {G : IntermediateField F Ω} {z : G} : z ∈ etaleRing H G ↔ (z : Ω) ∈ H :=
  Iff.rfl

theorem algebraMap_mem_etaleRing {G : IntermediateField F Ω} {x : F} :
    algebraMap F G x ∈ etaleRing H G ↔ algebraMap F Ω x ∈ H :=
  Iff.rfl

/-- The map from `S` to `R'_G`, if `S ⊆ H`. -/
def toEtale (G : IntermediateField F Ω) (hSH : ∀ x ∈ S, algebraMap F Ω x ∈ H) :
    S ↪ etaleRing H G where
  toFun x := ⟨algebraMap F G x, hSH x x.2⟩
  inj' x y h := by
    have h' : algebraMap F G (x : F) = algebraMap F G y := congrArg Subtype.val h
    exact Subtype.ext ((algebraMap F G).injective h')

theorem coe_toEtale (G : IntermediateField F Ω) (hSH : ∀ x ∈ S, algebraMap F Ω x ∈ H) (x : S) :
    ((toEtale G hSH x : etaleRing H G) : G) = algebraMap F G x :=
  rfl

/-- **The set `D_S` in `R'_G`.** The image of `D_S` in the ring `R'_G`. -/
def paramsIn (G : IntermediateField F Ω) (hSH : ∀ x ∈ S, algebraMap F Ω x ∈ H) (DS : Finset S) :
    Finset (etaleRing H G) :=
  DS.map (toEtale G hSH)

variable {G : IntermediateField F Ω} (hSH : ∀ x ∈ S, algebraMap F Ω x ∈ H)

theorem params_ne_zero (hDS : ∀ x ∈ DS, (x : F) ≠ 0) :
    ∀ y ∈ paramsIn G hSH DS, ((y : etaleRing H G) : G) ≠ 0 := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
  rw [coe_toEtale, map_ne_zero]
  exact hDS x hx

/-- **A monomial of `(S, D_S)` is a monomial of `(R'_G, D_S)`.** -/
theorem isMonomial_etaleRing_of_isMonomial (hDS : ∀ x ∈ DS, (x : F) ≠ 0) {y : F}
    (hy : IsMonomial S DS y) : IsMonomial (etaleRing H G) (paramsIn G hSH DS) (algebraMap F G y) :=
  Singularity.IsMonomial.map (F := G) (R' := etaleRing H G) (D' := paramsIn G hSH DS)
    (fun a ha => hSH a ha) (params_ne_zero hSH hDS)
    (fun _ hx => isMonomial_of_mem (Finset.mem_map_of_mem (toEtale G hSH) hx)) hy

/-- **A monomial of `(R'_G, D_S)` is a unit of `H` times a monomial of `(S, D_S)`.** -/
theorem exists_of_isMonomial_etaleRing {z : G}
    (hz : IsMonomial (etaleRing H G) (paramsIn G hSH DS) z) :
    ∃ u : Ω, u ≠ 0 ∧ u ∈ H ∧ u⁻¹ ∈ H ∧ ∃ y : F, IsMonomial S DS y ∧
      (z : Ω) = u * algebraMap F Ω y := by
  obtain ⟨w, hw, a, rfl⟩ := hz
  refine ⟨((w : G) : Ω), ?_, w.2, ?_, ∏ x ∈ DS, (x : F) ^ a (toEtale G hSH x),
    ⟨1, isUnit_one, fun x => a (toEtale G hSH x), by rw [Subalgebra.coe_one, one_mul]⟩, ?_⟩
  · have h0 : ((w : etaleRing H G) : G) ≠ 0 := ne_zero_of_isUnit hw
    exact fun h => h0 (Subtype.ext h)
  · have h := inv_mem_of_isUnit hw
    rw [mem_etaleRing, IntermediateField.coe_inv] at h
    exact h
  · rw [paramsIn, Finset.prod_map, IntermediateField.coe_mul, map_prod]
    change ((w : G) : Ω) * algebraMap G Ω (∏ x ∈ DS, ((toEtale G hSH x : etaleRing H G) : G) ^
      a (toEtale G hSH x)) = _
    rw [map_prod]
    congr 1
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [map_zpow₀, map_zpow₀, coe_toEtale]
    rfl

variable (hHS : ∀ x : F, algebraMap F Ω x ∈ H → x ∈ S)
include hHS

/-- **Lemma 9.85.23, the monomials** (Volume 9 of the handbook). Let `H ∩ F ⊆ S`. An element of `F` that is a monomial of `(R'_G, D_S)` is a monomial of `(S, D_S)`. -/
theorem isMonomial_of_isMonomial_etaleRing (hDS : ∀ x ∈ DS, (x : F) ≠ 0) {s : F}
    (hs : IsMonomial (etaleRing H G) (paramsIn G hSH DS) (algebraMap F G s)) :
    IsMonomial S DS s := by
  obtain ⟨u, hu0, hu, hu', y, hy, hsy⟩ := exists_of_isMonomial_etaleRing hSH hs
  have hy0 : y ≠ 0 := by
    obtain ⟨v, hv, b, rfl⟩ := hy
    refine mul_ne_zero (ne_zero_of_isUnit hv) (Finset.prod_ne_zero_iff.mpr fun x hx => ?_)
    exact zpow_ne_zero _ (hDS x hx)
  have hsy' : algebraMap F Ω s = u * algebraMap F Ω y := hsy
  have hw : algebraMap F Ω (s / y) = u := by
    rw [map_div₀, hsy', mul_div_cancel_right₀ _ ((map_ne_zero _).mpr hy0)]
  have hws : s / y ∈ S := hHS _ (hw ▸ hu)
  have hws' : (s / y)⁻¹ ∈ S := hHS _ (by rw [map_inv₀, hw]; exact hu')
  have hw0 : s / y ≠ 0 := by
    intro h
    rw [h, map_zero] at hw
    exact hu0 hw.symm
  have hmono : IsMonomial S DS (s / y * y) :=
    (isMonomial_of_inv_mem hws hws' hw0).mul hDS hy
  rwa [div_mul_cancel₀ s hy0] at hmono

/-- **Lemma 9.85.23** (Volume 9 of the handbook, the descent of étale states). Let `S ⊆ H` and `H ∩ F ⊆ S`, and let `(S, D_S)` be a state of `F`. Let `(A_0, D_0, P)` be a problem of `F` such that `A_0 ⊆ R'_G`, the elements of `D_0` and of `P` are monomials of `(R'_G, D_S)`, and `P` is totally ordered by divisibility in `R'_G`. Then `(S, D_S)` solves the problem. -/
theorem solves_of_etale {W : ValuationSubring Ω} (hS : IsState (W.comap (algebraMap F Ω)) S DS)
    {A₀ : Subalgebra k F} {D₀ : Finset A₀} {P : Finset F}
    (hA : ∀ a ∈ A₀, algebraMap F G a ∈ etaleRing H G)
    (hD₀ : ∀ x ∈ D₀, IsMonomial (etaleRing H G) (paramsIn G hSH DS) (algebraMap F G (x : F)))
    (hP : ∀ s ∈ P, IsMonomial (etaleRing H G) (paramsIn G hSH DS) (algebraMap F G s))
    (hord : ∀ s ∈ P, ∀ s' ∈ P, DividesIn (etaleRing H G) (algebraMap F G s) (algebraMap F G s') ∨
      DividesIn (etaleRing H G) (algebraMap F G s') (algebraMap F G s)) :
    Solves (W.comap (algebraMap F Ω)) D₀ P S DS := by
  have hDS : ∀ x ∈ DS, (x : F) ≠ 0 := fun x hx => hS.ne_zero hx
  have hdiv : ∀ {s s' : F}, DividesIn (etaleRing H G) (algebraMap F G s) (algebraMap F G s') →
      DividesIn S s s' := by
    intro s s' h
    have h' : algebraMap F G (s' / s) ∈ etaleRing H G := by rw [map_div₀]; exact h
    exact hHS _ h'
  refine ⟨⟨hS, fun a ha => hHS a (hA a ha), fun x hx =>
    isMonomial_of_isMonomial_etaleRing hSH hHS hDS (hD₀ x hx)⟩,
    fun s hs => isMonomial_of_isMonomial_etaleRing hSH hHS hDS (hP s hs), fun s hs s' hs' => ?_⟩
  rcases hord s hs s' hs' with h | h
  · exact Or.inl (hdiv h)
  · exact Or.inr (hdiv h)

end Etale

/-! ### Descendable states -/

section Descendable

/-- **Definition 9.86.1** (Volume 9 of the handbook, descendable states). The state `(R, D)` of `G` is `F`-descendable by the state `(S, D_S)` of `F`, with `H` in the place of `S^h`: `R ⊆ H`, and each `d ∈ D` is `d = u y` with `u` a unit of `H` and `y` a monomial of `(S, D_S)`. -/
def IsDescendableBy (H : Subalgebra k Ω) (S : Subalgebra k F) (DS : Finset S)
    {G : IntermediateField F Ω} (R : Subalgebra k G) (D : Finset R) : Prop :=
  (∀ r ∈ R, (r : Ω) ∈ H) ∧ ∀ d ∈ D, ∃ u : Ω, u ≠ 0 ∧ u ∈ H ∧ u⁻¹ ∈ H ∧
    ∃ y : F, IsMonomial S DS y ∧ (((d : R) : G) : Ω) = u * algebraMap F Ω y

variable {H : Subalgebra k Ω} {S : Subalgebra k F} {DS : Finset S} {G : IntermediateField F Ω}
  {R : Subalgebra k G} {D : Finset R} (hSH : ∀ x ∈ S, algebraMap F Ω x ∈ H)

/-- **Lemma 9.86.2** (Volume 9 of the handbook, descendable means below the étale state). Let `S ⊆ H`, and let the elements of `D` and of `D_S` be nonzero. Then `(R, D)` is `F`-descendable by `(S, D_S)` if and only if `R ⊆ R'_G` and each element of `D` is a monomial of `(R'_G, D_S)`. -/
theorem isDescendableBy_iff (hD : ∀ d ∈ D, ((d : R) : G) ≠ 0) (hDS : ∀ x ∈ DS, (x : F) ≠ 0) :
    IsDescendableBy H S DS R D ↔ R ≤ etaleRing H G ∧
      ∀ d ∈ D, IsMonomial (etaleRing H G) (paramsIn G hSH DS) ((d : R) : G) := by
  constructor
  · rintro ⟨hR, hD'⟩
    refine ⟨fun r hr => hR r hr, fun d hd => ?_⟩
    obtain ⟨u, hu0, hu, hu', y, hy, hdy⟩ := hD' d hd
    have hy0 : algebraMap F Ω y ≠ 0 := by
      intro h
      rw [h, mul_zero] at hdy
      exact hD d hd (Subtype.ext hdy)
    have huG : u ∈ G := by
      have : u = (((d : R) : G) : Ω) / algebraMap F Ω y := by
        rw [hdy, mul_div_cancel_right₀ _ hy0]
      rw [this]
      exact G.div_mem (d : G).2 (IntermediateField.algebraMap_mem G y)
    have hu'G : u⁻¹ ∈ G := G.inv_mem huG
    have hmu : IsMonomial (etaleRing H G) (paramsIn G hSH DS) (⟨u, huG⟩ : G) :=
      isMonomial_of_inv_mem (A := etaleRing H G) (x := (⟨u, huG⟩ : G)) hu
        (by rw [mem_etaleRing]; exact hu') (fun h => hu0 (congrArg Subtype.val h))
    have hmy := isMonomial_etaleRing_of_isMonomial (G := G) hSH hDS hy
    have hprod := hmu.mul (params_ne_zero hSH hDS) hmy
    convert hprod using 1
    exact Subtype.ext hdy
  · rintro ⟨hR, hD'⟩
    refine ⟨fun r hr => hR hr, fun d hd => ?_⟩
    exact exists_of_isMonomial_etaleRing hSH (hD' d hd)

/-- **Lemma 9.86.2, the form with states** (Volume 9 of the handbook). Let `(R, D)` be a state of `G`, let `(S, D_S)` be a state of `F` with `S ⊆ H`, and let `(R'_G, D_S)` be a state of `G`. Then `(R, D)` is `F`-descendable by `(S, D_S)` if and only if `(R'_G, D_S)` is later than `(R, D)`. -/
theorem isDescendableBy_iff_isLaterState {W : ValuationSubring Ω}
    (hR : IsState (W.comap (algebraMap G Ω)) R D) (hS : IsState (W.comap (algebraMap F Ω)) S DS)
    (hE : IsState (W.comap (algebraMap G Ω)) (etaleRing H G) (paramsIn G hSH DS)) :
    IsDescendableBy H S DS R D ↔
      IsLaterState (W.comap (algebraMap G Ω)) R D (etaleRing H G) (paramsIn G hSH DS) := by
  rw [isDescendableBy_iff hSH (fun d hd => hR.ne_zero hd) (fun x hx => hS.ne_zero hx)]
  exact ⟨fun h => ⟨hE, h⟩, fun h => h.2⟩

variable (hHS : ∀ x : F, algebraMap F Ω x ∈ H → x ∈ S)
include hSH hHS

/-- **Theorem 9.86.3, part 1** (Volume 9 of the handbook). Let `S ⊆ H` and `H ∩ F ⊆ S`, and let `(S, D_S)` be a state of `F`. Let a state `(R, D)` of `G` solve a problem `(A_0, D_0, P)` of `F`, and let it be `F`-descendable by `(S, D_S)`. Then `(S, D_S)` solves the problem. -/
theorem solves_of_isDescendableBy {W : ValuationSubring Ω}
    (hS : IsState (W.comap (algebraMap F Ω)) S DS) {A₀ : Subalgebra k F} {D₀ : Finset A₀}
    {P : Finset F} (hsol : SolvesIn W G D₀ P R D) (hdesc : IsDescendableBy H S DS R D) :
    Solves (W.comap (algebraMap F Ω)) D₀ P S DS := by
  obtain ⟨hR, hA, hD₀, hP, hord⟩ := hsol
  have hDS : ∀ x ∈ DS, (x : F) ≠ 0 := fun x hx => hS.ne_zero hx
  obtain ⟨hle, hDm⟩ :=
    (isDescendableBy_iff hSH (fun d hd => hR.ne_zero hd) hDS).mp hdesc
  have hRE : ∀ a ∈ R, algebraMap G G a ∈ etaleRing H G := fun a ha => hle ha
  have hmono : ∀ {z : G}, IsMonomial R D z → IsMonomial (etaleRing H G) (paramsIn G hSH DS) z :=
    fun hz => hz.map hRE (params_ne_zero hSH hDS) hDm
  refine solves_of_etale hSH hHS hS (fun a ha => hle (hA a ha)) (fun x hx => hmono (hD₀ x hx))
    (fun s hs => hmono (hP s hs)) fun s hs s' hs' => ?_
  rcases hord s hs s' hs' with h | h
  · exact Or.inl (h.map hRE)
  · exact Or.inr (h.map hRE)

end Descendable

/-! ### The henselizations of the states -/

section Henselization

variable (k) in
/-- **The henselizations of the states of `F`** (Volume 9, Section 3.45, Lemmas 3.45.7 and 3.45.8 of the handbook). The map `hens` sends a `k`-subalgebra `S` of `F` to a `k`-subalgebra `S^h` of `Ω`, with the properties of the henselization that the proofs of Section 9.86 use:

* `map_mem`: `S ⊆ S^h` for a state `S`;
* `mem_of_map_mem`: `S^h ∩ F ⊆ S` for a state `S` (Lemma 3.45.7, part 4);
* `inv_mem`: an element of `S^h` of value `1` is a unit of `S^h` (the map `S^h → 𝒪_{F^h}` is local);
* `cofinal`: for a finite set `Z ⊆ 𝒪_{F^h}` there is a finite set `T ⊆ 𝒪_F` such that `Z ⊆ S^h` for each state `S` of `F` with `T ⊆ S` (Steps 1 and 3 of the proof of Lemma 3.45.8). -/
structure IsHenselizationOfStates (W : ValuationSubring Ω)
    (hens : Subalgebra k F → Subalgebra k Ω) : Prop where
  map_mem : ∀ (S : Subalgebra k F) (DS : Finset S), IsState (W.comap (algebraMap F Ω)) S DS →
    ∀ x ∈ S, algebraMap F Ω x ∈ hens S
  mem_of_map_mem : ∀ (S : Subalgebra k F) (DS : Finset S),
    IsState (W.comap (algebraMap F Ω)) S DS → ∀ x : F, algebraMap F Ω x ∈ hens S → x ∈ S
  inv_mem : ∀ (S : Subalgebra k F) (DS : Finset S), IsState (W.comap (algebraMap F Ω)) S DS →
    ∀ z ∈ hens S, W.valuation z = 1 → z⁻¹ ∈ hens S
  cofinal : ∀ Z : Finset Ω, (∀ z ∈ Z, z ∈ W ∧ z ∈ henselizationOver (F := F) W) →
    ∃ T : Finset F, (∀ t ∈ T, algebraMap F Ω t ∈ W) ∧ ∀ (S : Subalgebra k F) (DS : Finset S),
      IsState (W.comap (algebraMap F Ω)) S DS → (∀ t ∈ T, t ∈ S) → ∀ z ∈ Z, z ∈ hens S

/-- **Definition 9.86.1, the second part** (Volume 9 of the handbook). The state `(R, D)` of `G` is `F`-descendable: it is `F`-descendable by some state `(S, D_S)` of `F`, with `hens S` in the place of `S^h`. -/
def IsDescendable (W : ValuationSubring Ω) (hens : Subalgebra k F → Subalgebra k Ω)
    {G : IntermediateField F Ω} (R : Subalgebra k G) (D : Finset R) : Prop :=
  ∃ (S : Subalgebra k F) (DS : Finset S), IsState (W.comap (algebraMap F Ω)) S DS ∧
    IsDescendableBy (hens S) S DS R D

variable {W : ValuationSubring Ω} {hens : Subalgebra k F → Subalgebra k Ω}

/-- **Theorem 9.86.3, part 1, with the henselization** (Volume 9 of the handbook). A state of `G` that solves a problem of `F` and is `F`-descendable gives a state of `F` that solves the problem. -/
theorem exists_solves_of_isDescendable (hh : IsHenselizationOfStates k W hens)
    {G : IntermediateField F Ω} {R : Subalgebra k G} {D : Finset R} {A₀ : Subalgebra k F}
    {D₀ : Finset A₀} {P : Finset F} (hsol : SolvesIn W G D₀ P R D)
    (hdesc : IsDescendable W hens R D) :
    ∃ (S : Subalgebra k F) (DS : Finset S), Solves (W.comap (algebraMap F Ω)) D₀ P S DS := by
  obtain ⟨S, DS, hS, hd⟩ := hdesc
  exact ⟨S, DS, solves_of_isDescendableBy (hh.map_mem S DS hS) (hh.mem_of_map_mem S DS hS) hS
    hsol hd⟩

/-- **The remark after Proposition 9.86.6** (Volume 9 of the handbook). SD(`G/F`) holds if each state of `G` that solves a problem of `F` is `F`-descendable. -/
theorem stateDescent_of_forall_isDescendable (hh : IsHenselizationOfStates k W hens)
    {G : IntermediateField F Ω}
    (h : ∀ (A₀ : Subalgebra k F) (D₀ : Finset A₀) (P : Finset F) (R : Subalgebra k G)
      (D : Finset R), SolvesIn W G D₀ P R D → IsDescendable W hens R D) :
    StateDescent k W G := by
  rintro A₀ D₀ - P - ⟨R, D, hsol⟩
  exact exists_solves_of_isDescendable hh hsol (h A₀ D₀ P R D hsol)

omit [Algebra k Ω] in
/-- The units of the ring of a state have value `1`. -/
theorem valuation_eq_one_of_isUnit {K : Type*} [Field K] [Algebra k K] [Algebra K Ω]
    {R : Subalgebra k K} {D : Finset R} (hR : IsState (W.comap (algebraMap K Ω)) R D) {a : R}
    (ha : IsUnit a) : W.valuation (algebraMap K Ω a) = 1 := by
  have h1 : (a : K) ∈ W.comap (algebraMap K Ω) := hR.mem a.2
  have h2 : (a : K)⁻¹ ∈ W.comap (algebraMap K Ω) := hR.mem (inv_mem_of_isUnit ha)
  have h3 : algebraMap K Ω a * algebraMap K Ω (a : K)⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ (ne_zero_of_isUnit ha), map_one]
  exact valuation_eq_one_of_mul_eq_one h1 h2 h3

/-- **Theorem 9.86.3, part 2** (Volume 9 of the handbook). Assume M(`F`), and let `F^h/F` be immediate on `G`. Let `G ⊆ F^h`, let `(R, D)` be a state of `G`, and let `(A_0, D_0)` be a state of `F`. Then there is a state `(S, D_S)` of `F`, later than `(A_0, D_0)`, such that `(R, D)` is `F`-descendable by `(S, D_S)`. -/
theorem exists_isDescendableBy (hh : IsHenselizationOfStates k W hens)
    {G : IntermediateField F Ω} (hG : G ≤ henselizationOver (F := F) W)
    (himm : ∀ z ∈ G, z ≠ 0 → ∃ c : F, W.valuation (z - algebraMap F Ω c) < W.valuation z)
    (hM : HasPropertyM k (W.comap (algebraMap F Ω))) {R : Subalgebra k G} {D : Finset R}
    (hR : IsState (W.comap (algebraMap G Ω)) R D) {A₀ : Subalgebra k F} {D₀ : Finset A₀}
    (hA₀ : IsState (W.comap (algebraMap F Ω)) A₀ D₀) :
    ∃ (S : Subalgebra k F) (DS : Finset S), IsLaterState (W.comap (algebraMap F Ω)) A₀ D₀ S DS ∧
      IsDescendableBy (hens S) S DS R D := by
  classical
  -- Step 1: the generators of `R`, and the elements `d_0` and `v_d = d / d_0`.
  have hess : Algebra.EssFiniteType k R := by obtain ⟨_, h, -⟩ := hR; exact h
  obtain ⟨σ, hσ⟩ := exists_map_mem_locSubalgebra (V := W) R (IsScalarTower.toAlgHom k G Ω)
    (fun a ha => valuation_eq_one_of_isUnit hR ha)
  have hc : ∀ d : R, ∃ c : F, d ∈ D →
      W.valuation (((d : G) : Ω) - algebraMap F Ω c) < W.valuation ((d : G) : Ω) := by
    intro d
    by_cases hd : d ∈ D
    · have hd0 : ((d : G) : Ω) ≠ 0 := fun h => hR.ne_zero hd (Subtype.ext h)
      obtain ⟨c, hc⟩ := himm _ (d : G).2 hd0
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => absurd h hd⟩
  choose c hc using hc
  have hvc : ∀ d ∈ D, W.valuation (algebraMap F Ω (c d)) = W.valuation ((d : G) : Ω) :=
    fun d hd => Valuation.map_eq_of_sub_lt _ (by rw [Valuation.map_sub_swap]; exact hc d hd)
  have hd0 : ∀ d ∈ D, ((d : G) : Ω) ≠ 0 := fun d hd h => hR.ne_zero hd (Subtype.ext h)
  have hc0 : ∀ d ∈ D, algebraMap F Ω (c d) ≠ 0 := by
    intro d hd h
    have := hvc d hd
    rw [h, map_zero] at this
    exact hd0 d hd ((W.valuation.zero_iff).mp this.symm)
  have hcF0 : ∀ d ∈ D, c d ≠ 0 := fun d hd h => hc0 d hd (by rw [h, map_zero])
  set v : R → Ω := fun d => ((d : G) : Ω) / algebraMap F Ω (c d) with hv
  have hv1 : ∀ d ∈ D, W.valuation (v d) = 1 := by
    intro d hd
    rw [hv, map_div₀, hvc d hd, div_self ((W.valuation.ne_zero_iff).mpr (hd0 d hd))]
  have hvG : ∀ d ∈ D, v d ∈ G :=
    fun d _ => G.div_mem (d : G).2 (IntermediateField.algebraMap_mem G (c d))
  have hvinv : ∀ d, (v d)⁻¹ = algebraMap F Ω (c d) / ((d : G) : Ω) := fun d => inv_div _ _
  -- Step 2: one ring `S_1`, given by a finite set `T`.
  set Z : Finset Ω := σ.image (fun a : R => (((a : R) : G) : Ω)) ∪ D.image v ∪
    D.image (fun d => (v d)⁻¹)
    with hZ
  have hZW : ∀ z ∈ Z, z ∈ W ∧ z ∈ henselizationOver (F := F) W := by
    intro z hz
    simp only [hZ, Finset.mem_union, Finset.mem_image] at hz
    rcases hz with (⟨a, -, rfl⟩ | ⟨d, hd, rfl⟩) | ⟨d, hd, rfl⟩
    · exact ⟨hR.mem a.2, hG (a : G).2⟩
    · refine ⟨?_, hG (hvG d hd)⟩
      rw [← W.valuation_le_one_iff, hv1 d hd]
    · refine ⟨?_, hG (G.inv_mem (hvG d hd))⟩
      rw [← W.valuation_le_one_iff, map_inv₀, hv1 d hd, inv_one]
  obtain ⟨T, hTW, hT⟩ := hh.cofinal Z hZW
  -- Step 3: one use of M(`F`).
  set P : Finset F := insert 1 (T.filter (· ≠ 0) ∪ D.image c) with hP
  have hP0 : ∀ s ∈ P, s ≠ 0 := by
    intro s hs
    simp only [hP, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
      Finset.mem_image] at hs
    rcases hs with rfl | ⟨-, hs⟩ | ⟨d, hd, rfl⟩
    · exact one_ne_zero
    · exact hs
    · exact hcF0 d hd
  obtain ⟨S, DS, hlater, hmono, hord⟩ := hM.2 A₀ D₀ hA₀ P hP0
  have hS := hlater.1
  have h1P : (1 : F) ∈ P := Finset.mem_insert_self _ _
  have hTS : ∀ t ∈ T, t ∈ S := by
    intro t ht
    by_cases ht0 : t = 0
    · rw [ht0]; exact S.zero_mem
    have htP : t ∈ P := by
      simp only [hP, Finset.mem_insert, Finset.mem_union, Finset.mem_filter]
      exact Or.inr (Or.inl ⟨ht, ht0⟩)
    exact hS.mem_of_dividesIn (hTW t ht) ht0 (hord t htP 1 h1P)
  have hZS := hT S DS hS hTS
  -- Step 4: descendability.
  have hloc : locSubalgebra W (hens S) ≤ hens S := by
    rintro _ ⟨a, ha, b, hb, hvb, rfl⟩
    rw [div_eq_mul_inv]
    exact (hens S).mul_mem ha (hh.inv_mem S DS hS b hb hvb)
  refine ⟨S, DS, hlater, fun r hr => ?_, fun d hd => ?_⟩
  · have hσS : ∀ a ∈ σ, IsScalarTower.toAlgHom k G Ω a ∈ hens S := by
      intro a ha
      apply hZS
      simp only [hZ, Finset.mem_union, Finset.mem_image]
      exact Or.inl (Or.inl ⟨a, ha, rfl⟩)
    exact hloc (hσ (hens S) hσS ⟨r, hr⟩)
  · refine ⟨v d, ?_, ?_, ?_, c d, ?_, ?_⟩
    · exact div_ne_zero (hd0 d hd) (hc0 d hd)
    · apply hZS
      simp only [hZ, Finset.mem_union, Finset.mem_image]
      exact Or.inl (Or.inr ⟨d, hd, rfl⟩)
    · apply hZS
      simp only [hZ, Finset.mem_union, Finset.mem_image]
      exact Or.inr ⟨d, hd, rfl⟩
    · apply hmono
      simp only [hP, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
      exact Or.inr (Or.inr ⟨d, hd, rfl⟩)
    · rw [hv]
      exact (div_mul_cancel₀ _ (hc0 d hd)).symm

/-- **Corollary 9.86.4, items 1 and 2** (Volume 9 of the handbook). Let `F^h/F` be immediate, and let `F` have a state. Then M(`F`) holds if and only if each state of each `G ∈ Ext(F)` is `F`-descendable. -/
theorem hasPropertyM_iff_forall_isDescendable (hh : IsHenselizationOfStates k W hens)
    (himm : ∀ z ∈ henselizationOver (F := F) W, z ≠ 0 →
      ∃ c : F, W.valuation (z - algebraMap F Ω c) < W.valuation z)
    (hMh : HasPropertyMh k F W) :
    HasPropertyM k (W.comap (algebraMap F Ω)) ↔ ∀ G ∈ henselExt F W, ∀ (R : Subalgebra k G)
      (D : Finset R), IsState (W.comap (algebraMap G Ω)) R D → IsDescendable W hens R D := by
  constructor
  · intro hM G hG R D hR
    obtain ⟨A₀, D₀, hA₀⟩ := hM.1
    obtain ⟨S, DS, hlater, hd⟩ := exists_isDescendableBy hh hG.2
      (fun z hz => himm z (hG.2 hz)) hM hR hA₀
    exact ⟨S, DS, hlater.1, hd⟩
  · intro h
    refine ⟨hMh.1, fun A₀ D₀ hA₀ P hP => ?_⟩
    obtain ⟨G, hG, R, D, hsol⟩ := hMh.2 A₀ D₀ hA₀ P hP
    exact exists_solves_of_isDescendable hh hsol (h G hG R D hsol.1)

/-- **Corollary 9.86.4, items 1 and 3** (Volume 9 of the handbook). Let `F^h/F` be immediate, and let M^h(`F`) hold. Then M(`F`) holds if and only if each problem of `F` is solved by an `F`-descendable state of some `G ∈ Ext(F)`. -/
theorem hasPropertyM_iff_exists_isDescendable (hh : IsHenselizationOfStates k W hens)
    (himm : ∀ z ∈ henselizationOver (F := F) W, z ≠ 0 →
      ∃ c : F, W.valuation (z - algebraMap F Ω c) < W.valuation z)
    (hMh : HasPropertyMh k F W) :
    HasPropertyM k (W.comap (algebraMap F Ω)) ↔
      ∀ (A₀ : Subalgebra k F) (D₀ : Finset A₀), IsState (W.comap (algebraMap F Ω)) A₀ D₀ →
        ∀ P : Finset F, (∀ s ∈ P, s ≠ 0) → ∃ G ∈ henselExt F W, ∃ (R : Subalgebra k G)
          (D : Finset R), SolvesIn W G D₀ P R D ∧ IsDescendable W hens R D := by
  constructor
  · intro hM A₀ D₀ hA₀ P hP
    obtain ⟨G, hG, R, D, hsol⟩ := hMh.2 A₀ D₀ hA₀ P hP
    obtain ⟨S, DS, hlater, hd⟩ := exists_isDescendableBy hh hG.2
      (fun z hz => himm z (hG.2 hz)) hM hsol.1 hA₀
    exact ⟨G, hG, R, D, hsol, S, DS, hlater.1, hd⟩
  · intro h
    refine ⟨hMh.1, fun A₀ D₀ hA₀ P hP => ?_⟩
    obtain ⟨G, -, R, D, hsol, hd⟩ := h A₀ D₀ hA₀ P hP
    exact exists_solves_of_isDescendable hh hsol hd

/-- **Corollary 9.85.24** (Volume 9 of the handbook, M as an étale form of M^h). Let `F` have a state. Then M(`F`) holds if and only if the étale form of M^h(`F`) holds: for each problem `(A_0, D_0, P)` of `F` there are a field `G ∈ Ext(F)` and a state `(S, D_S)` of `F` such that the ring `R'_G = S^h ∩ G` and the set `D_S` satisfy the hypotheses of Lemma 9.85.23. -/
theorem hasPropertyM_iff_etale (hh : IsHenselizationOfStates k W hens)
    (hF : ∃ (A : Subalgebra k F) (D : Finset A), IsState (W.comap (algebraMap F Ω)) A D) :
    HasPropertyM k (W.comap (algebraMap F Ω)) ↔
      ∀ (A₀ : Subalgebra k F) (D₀ : Finset A₀), IsState (W.comap (algebraMap F Ω)) A₀ D₀ →
        ∀ P : Finset F, (∀ s ∈ P, s ≠ 0) → ∃ G ∈ henselExt F W, ∃ (S : Subalgebra k F)
          (DS : Finset S) (hS : IsState (W.comap (algebraMap F Ω)) S DS),
          (∀ a ∈ A₀, algebraMap F G a ∈ etaleRing (hens S) G) ∧
          (∀ x ∈ D₀, IsMonomial (etaleRing (hens S) G) (paramsIn G (hh.map_mem S DS hS) DS)
            (algebraMap F G (x : F))) ∧
          (∀ s ∈ P, IsMonomial (etaleRing (hens S) G) (paramsIn G (hh.map_mem S DS hS) DS)
            (algebraMap F G s)) ∧
          ∀ s ∈ P, ∀ s' ∈ P, DividesIn (etaleRing (hens S) G) (algebraMap F G s)
            (algebraMap F G s') ∨ DividesIn (etaleRing (hens S) G) (algebraMap F G s')
            (algebraMap F G s) := by
  constructor
  · intro hM A₀ D₀ hA₀ P hP
    obtain ⟨S, DS, hlater, hmono, hord⟩ := hM.2 A₀ D₀ hA₀ P hP
    have hS := hlater.1
    have hSH := hh.map_mem S DS hS
    have hDS : ∀ x ∈ DS, (x : F) ≠ 0 := fun x hx => hS.ne_zero hx
    have hdiv : ∀ {s s' : F}, DividesIn S s s' →
        DividesIn (etaleRing (hens S) (⊥ : IntermediateField F Ω)) (algebraMap F _ s)
          (algebraMap F _ s') := by
      intro s s' h
      have h' := hSH _ h
      change algebraMap F _ s' / algebraMap F _ s ∈ etaleRing (hens S) _
      rw [← map_div₀]
      exact h'
    refine ⟨⊥, ⟨inferInstance, bot_le⟩, S, DS, hS, fun a ha => hSH a (hlater.2.1 ha),
      fun x hx => isMonomial_etaleRing_of_isMonomial hSH hDS (hlater.2.2 x hx),
      fun s hs => isMonomial_etaleRing_of_isMonomial hSH hDS (hmono s hs),
      fun s hs s' hs' => ?_⟩
    rcases hord s hs s' hs' with h | h
    · exact Or.inl (hdiv h)
    · exact Or.inr (hdiv h)
  · intro h
    refine ⟨hF, fun A₀ D₀ hA₀ P hP => ?_⟩
    obtain ⟨G, -, S, DS, hS, hA, hD₀, hPm, hord⟩ := h A₀ D₀ hA₀ P hP
    exact ⟨S, DS, solves_of_etale (hh.map_mem S DS hS) (hh.mem_of_map_mem S DS hS) hS hA hD₀
      hPm hord⟩

end Henselization

/-! ### The fields of `Ext(F)` with the property M -/

section Remark

variable {W : ValuationSubring Ω}

omit [Algebra k Ω] [IsScalarTower k F Ω] in
/-- The units of the ring of a state of `F` map to elements of value `1` of `G`. -/
theorem valuation_algebraMap_eq_one_of_isUnit {G : IntermediateField F Ω} {A : Subalgebra k F}
    {D : Finset A} (hA : IsState (W.comap (algebraMap F Ω)) A D) {a : A} (ha : IsUnit a) :
    (W.comap (algebraMap G Ω)).valuation (algebraMap F G a) = 1 := by
  have h1 : algebraMap F G a ∈ W.comap (algebraMap G Ω) := hA.mem a.2
  have h2 : algebraMap F G (a : F)⁻¹ ∈ W.comap (algebraMap G Ω) := hA.mem (inv_mem_of_isUnit ha)
  have h3 : algebraMap F G a * algebraMap F G (a : F)⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ (ne_zero_of_isUnit ha), map_one]
  exact valuation_eq_one_of_mul_eq_one h1 h2 h3

/-- **Remark 9.85.26, item 1, the first step** (Volume 9 of the handbook). Let `F` have a state, and let M(`G`) hold for a field `G ⊇ F`. Then each problem of `F` is solved by a state of `G`. -/
theorem hasPropertyMIn_singleton_of_hasPropertyM {G : IntermediateField F Ω}
    (hF : ∃ (A : Subalgebra k F) (D : Finset A), IsState (W.comap (algebraMap F Ω)) A D)
    (hMG : HasPropertyM k (W.comap (algebraMap G Ω))) : HasPropertyMIn k W {G} := by
  classical
  refine ⟨hF, fun A₀ D₀ hA₀ P hP => ⟨G, rfl, ?_⟩⟩
  have hess : Algebra.EssFiniteType k A₀ := by obtain ⟨_, h, -⟩ := hA₀; exact h
  obtain ⟨σ, hσ⟩ := exists_map_mem_locSubalgebra (V := W.comap (algebraMap G Ω)) A₀
    (IsScalarTower.toAlgHom k F G) (fun a ha => valuation_algebraMap_eq_one_of_isUnit hA₀ ha)
  obtain ⟨⟨A, D, hAD⟩, hMG2⟩ := hMG
  set Q : Finset G := insert 1 ((σ.image fun a : A₀ => algebraMap F G a).filter (· ≠ 0) ∪
    D₀.image (fun x : A₀ => algebraMap F G x) ∪ P.image (algebraMap F G)) with hQ
  have hQ0 : ∀ s ∈ Q, s ≠ 0 := by
    intro s hs
    simp only [hQ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
      Finset.mem_image] at hs
    rcases hs with rfl | (⟨-, hs⟩ | ⟨x, hx, rfl⟩) | ⟨s, hs, rfl⟩
    · exact one_ne_zero
    · exact hs
    · exact (map_ne_zero _).mpr (hA₀.ne_zero hx)
    · exact (map_ne_zero _).mpr (hP s hs)
  obtain ⟨R, D', hlater, hmono, hord⟩ := hMG2 A D hAD Q hQ0
  have hR := hlater.1
  have h1Q : (1 : G) ∈ Q := Finset.mem_insert_self _ _
  have hσR : ∀ a ∈ σ, IsScalarTower.toAlgHom k F G a ∈ R := by
    intro a ha
    by_cases h0 : algebraMap F G a = 0
    · change algebraMap F G a ∈ R
      rw [h0]
      exact R.zero_mem
    have haQ : algebraMap F G a ∈ Q := by
      simp only [hQ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter, Finset.mem_image]
      exact Or.inr (Or.inl (Or.inl ⟨⟨a, ha, rfl⟩, h0⟩))
    exact hR.mem_of_dividesIn (hA₀.mem a.2) h0 (hord _ haQ 1 h1Q)
  have hAR : ∀ a ∈ A₀, algebraMap F G a ∈ R :=
    fun a ha => locSubalgebra_le_of_isState hR (hσ R hσR ⟨a, ha⟩)
  refine ⟨R, D', hR, hAR, fun x hx => hmono _ ?_, fun s hs => hmono _ ?_,
    fun s hs s' hs' => hord _ ?_ _ ?_⟩
  · simp only [hQ, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
    exact Or.inr (Or.inl (Or.inr ⟨x, hx, rfl⟩))
  · simp only [hQ, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
    exact Or.inr (Or.inr ⟨s, hs, rfl⟩)
  · simp only [hQ, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
    exact Or.inr (Or.inr ⟨s, hs, rfl⟩)
  · simp only [hQ, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
    exact Or.inr (Or.inr ⟨s', hs', rfl⟩)

/-- **Remark 9.85.26, item 1** (Volume 9 of the handbook). Let `F` have a state, and let M(`G`) hold for some `G ∈ Ext(F)`. Then M^h(`F`) holds. -/
theorem hasPropertyMh_of_hasPropertyM {G : IntermediateField F Ω} (hG : G ∈ henselExt F W)
    (hF : ∃ (A : Subalgebra k F) (D : Finset A), IsState (W.comap (algebraMap F Ω)) A D)
    (hMG : HasPropertyM k (W.comap (algebraMap G Ω))) : HasPropertyMh k F W :=
  (hasPropertyMIn_singleton_of_hasPropertyM hF hMG).mono (Set.singleton_subset_iff.mpr hG)

/-- **Remark 9.85.26, item 1, the consequence** (Volume 9 of the handbook). Let `F` have a state. A positive answer to Question 9.85.25 at `F` gives a positive answer to Question 3.59.15 for each `G ∈ Ext(F)`: M(`G`) implies M(`F`). -/
theorem hasPropertyM_of_questionAt (hQ : QuestionAt k F W) {G : IntermediateField F Ω}
    (hG : G ∈ henselExt F W)
    (hF : ∃ (A : Subalgebra k F) (D : Finset A), IsState (W.comap (algebraMap F Ω)) A D)
    (hMG : HasPropertyM k (W.comap (algebraMap G Ω))) :
    HasPropertyM k (W.comap (algebraMap F Ω)) :=
  hQ (hasPropertyMh_of_hasPropertyM hG hF hMG)

end Remark

/-! ### Rank one -/

section RankOne

variable [IsAlgClosed Ω] [Algebra.IsAlgebraic F Ω] {W : ValuationSubring Ω}

omit [Algebra k F] [Algebra k Ω] [IsScalarTower k F Ω] in
/-- **The extension `F^h/F` is immediate in rank one** (Volume 9, Lemma 4.5.1 of the handbook). Let `Ω` be algebraically closed and algebraic over `F`, and let the valuation of `F` have rank one. For each `z ≠ 0` in `F^h` there is `c ∈ F` with `w(z - c) < w(z)`. This is the hypothesis `himm` of `exists_isDescendableBy`. -/
theorem exists_valuation_sub_lt_of_rankOne (hV : ringKrullDim (W.comap (algebraMap F Ω)) = 1)
    {z : Ω} (hz : z ∈ henselizationOver (F := F) W) (hz0 : z ≠ 0) :
    ∃ c : F, W.valuation (z - algebraMap F Ω c) < W.valuation z :=
  henselizationOver_le_valuationClosure (F := F) W
    (fun _ _ he hy => exists_valuation_pow_lt_of_comap_eq rfl hV he hy) hz z hz0

end RankOne

end T5DescentStates

end Singularity
