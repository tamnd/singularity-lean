/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.PropertyMLocalUniformization
import Singularity.Valuation.T1PropertyM
import Singularity.Valuation.T7ClassClosure
import Singularity.Valuation.T7TwoCases

/-!
# The property M across one purely inseparable step (Target T7, Level 7)

This file is part of the Lean plan for Target T7 of the milestone S14 (issue #685, Level 7, boxes A5 and B7). Target T7 adjoins to a valued field `K` of characteristic `p` a `p`-th root `z` of an element `a ∈ K` that is not a `p`-th power. Volume 9, Section 11.8 of the handbook asks that the property M goes up along this step. This is the form M of Target T7 (Definition 11.8.2). The property M is `Singularity.HasPropertyM`.

The setting is the setting of Section 3.50 of the handbook with `m = r`: `k` is an algebraically closed field of characteristic `p`, `K` is a function field over `k` of transcendence degree `r + 1`, and `V` is a valuation of `K/k` of rank 1 with residue field `k` and rational rank `r`. The step is a field `L` with `z ∈ L`, `z ^ p = a` and `L = K[z]`, and `W` is the valuation subring of `L` over `V`. This is the frame of `Singularity.LocalUniformizationPthRootStep`.

## Main definitions

* `Singularity.PropertyMPthRootStep`: the form M of Target T7 (Definition 11.8.2 of the handbook).
* `Singularity.PropertyMPthRootStepRamified` and `Singularity.PropertyMPthRootStepDefect`: the form M of Target T7 in case R and in case D. The statement in case D is Problem 2.8.19 of the handbook in the form M (Theorem 11.8.7, statement 2).
* `Singularity.PropertyMRamifiedRadicalStep`: the ramified radical step `z ^ p = g` with `ν(g) ∉ pΓ` keeps the property M. This is Lemma 3.50.10 of the handbook for `ℓ = p`, with Proposition 3.50.7 to pass between good rings and the property M. It is a named statement. `Singularity.T7RadicalStepM.propertyMRamifiedRadicalStep` proves it with no hypothesis.
* `Singularity.PropertyMPthRootStepFinitelyGenerated`: the form M of Target T7 when the value group of `V` is finitely generated (cell 3 of the milestone).

## Main results

* `Singularity.T7PropertyMStep.propertyM_pthRootStep_ramified`: **A5, first part**, case R keeps the property M, from `PropertyMRamifiedRadicalStep` (Proposition 11.8.3 of the handbook, which is Proposition 2.8.17, part 3).
* `Singularity.T7PropertyMStep.propertyMPthRootStep_of_cases` and `Singularity.T7PropertyMStep.propertyMPthRootStep_iff_defect`: the form M of Target T7 is the statement in case D, given `PropertyMRamifiedRadicalStep` (Theorem 11.8.7, statements 1 and 2).
* `Singularity.T7PropertyMStep.propertyM_pthRootStep_finitelyGenerated`: **A5, second part**, for a prime `p` the form M of Target T7 holds when the value group is finitely generated (Theorem 11.8.8, part 1). In particular Problem 2.8.19 holds in the form M for a finitely generated value group.
* `Singularity.T7PropertyMStep.propertyM_pthRootStep_rationalBase`: **B7, second part**, Proposition 11.8.6 of the handbook (Proposition 2.8.18) for the property M: the step is in case D, and the field above has the property M and local uniformization.

## The proof

Case R. Let `h` give the largest value `v(a - h ^ p)`. Put `g = a - h ^ p` and `z' = z - h`. Then `z' ^ p = g`, because the Frobenius map is additive, and `K[z'] = K[z]`. The value `v(g)` is not the value of a `p`-th power (`Singularity.valuation_sub_pow_ne_of_isLeast`), because the residue field `k` is perfect. So the ramified radical step applies to `g` and `z'`.

The finitely generated case. Let `W` be the valuation subring of `L = K(z)` over `V`. By `Singularity.T7ClassClosure`, `L` is a function field of transcendence degree `r + 1`, and `W` has rank 1, residue field `k`, a finitely generated value group and rational rank `r`. So the property M of Target T1 (`Singularity.T1PropertyM.propertyMDefectOneFinitelyGenerated_holds`) gives the property M of `W`. The hypothesis that `V` has the property M is not used.

The rational base. Let the values of `u_1, ..., u_r` generate the value group of `F`, and let `E = k(u, x)`. Each value of `F` is a value of `E`. In case R the element `θ - h` for a best approximation `h ∈ E` has a value that is not a value of `E` (`Singularity.valuation_sub_algebraMap_ne_of_isLeast`). So the step is in case D. The value group of `F` is finitely generated, so Target T1 gives the property M of `F`, and `Singularity.hasLocalUniformization_of_hasPropertyM` gives local uniformization.

## What is not proved

* This file proves case R only from the named statement `PropertyMRamifiedRadicalStep` (Lemma 3.50.10 with Proposition 3.50.7). The module `Singularity.Valuation.T7RadicalStepM` proves that statement with no hypothesis, so case R keeps the property M with no hypothesis (`Singularity.T7RadicalStepM.propertyMPthRootStepRamified`).
* Good rings (Definition 3.50.1) are not defined in Lean. So the parts of Propositions 2.8.17 and 2.8.18 on good rings are not in Lean: case R keeps a good ring, the Frobenius twist of a good ring (Proposition 2.8.17, parts 1 and 2), and a good ring of the field above in Proposition 2.8.18. Proposition 3.50.7 (M is the same as a good ring) is not in Lean.
* The proof of Proposition 2.8.18 in the handbook uses Volume 5, Theorem 4.8.6. The Lean proof uses Target T1 in place of it, as Theorem 11.7.5 of the handbook does. The Lean statement does not ask that `u, x` are algebraically independent, that the values of `u` are linearly independent, or that `F = E(θ)`.
* The form M of Target T7 in case D for a value group that is not finitely generated (Problem 2.8.19) is not proved in this file. It is solved by Theorem 7.14.1, part 1, with Theorem 5.1.1 for the tame fields, and proved in Lean for each `p` in `Singularity.Valuation.T7OpenProblems` (`Singularity.T7OpenProblems.propertyMPthRootStepDefect_holds`).
* Local uniformization in characteristic `p` in dimension 4 or more is open. This file does not prove it.

## References

* The handbook, Volume 9, Section 2.8 (Propositions 2.8.17 and 2.8.18, Problem 2.8.19) and Section 11.8 (Definition 11.8.2, Propositions 11.8.3 and 11.8.6, Theorems 11.8.7 and 11.8.8).
* The handbook, Volume 9, Section 3.50 (Lemma 3.50.10 and Proposition 3.50.7).
-/

open IsLocalRing

universe u

namespace Singularity

section Statements

/-- **The form M of Target T7** (Volume 9, Definition 11.8.2 of the handbook). Let `k` be an algebraically closed field with `CharP k p`, let `K` be a function field over `k` of transcendence degree `r + 1`, and let `V` be a valuation of `K/k` of rank 1 with residue field `k` and rational rank `r`. Assume that `K` has the property M for `V`. Let `a ∈ K` not be a `p`-th power, let `L = K[z]` with `z ^ p = a`, and let `W` be the valuation subring of `L` over `V`. Then `L` has the property M for `W`. This is a definition of a proposition, not an axiom. It is solved by Theorem 7.14.1, part 1, with Theorem 5.1.1 for the tame fields, and proved in Lean for each `p` as `Singularity.T7OpenProblems.propertyMPthRootStep_holds`. -/
def PropertyMPthRootStep (p r : ℕ) : Prop :=
  ∀ (k K : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K],
    IsFunctionField k K → Algebra.trdeg k K = (r + 1 : ℕ) →
      ∀ (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K],
        ringKrullDim V = 1 → Function.Surjective (algebraMap k (ResidueField V)) →
          rationalRank V = r → HasPropertyM k V → ∀ a : K, (∀ b : K, b ^ p ≠ a) →
            ∀ (L : Type u) [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L] (z : L),
              z ^ p = algebraMap K L a → Algebra.adjoin K {z} = ⊤ →
                ∀ W : ValuationSubring L, W.comap (algebraMap K L) = V → HasPropertyM k W

/-- **The form M of Target T7 in case R**: the statement `Singularity.PropertyMPthRootStep` for the elements `a` such that `A(a)` has a largest element in additive notation (`Singularity.HasBestPthPowerApproximation`). This is Volume 9, Proposition 11.8.3 of the handbook (Proposition 2.8.17, part 3) for the property M. It follows from `Singularity.PropertyMRamifiedRadicalStep` (`Singularity.T7PropertyMStep.propertyM_pthRootStep_ramified`). -/
def PropertyMPthRootStepRamified (p r : ℕ) : Prop :=
  ∀ (k K : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K],
    IsFunctionField k K → Algebra.trdeg k K = (r + 1 : ℕ) →
      ∀ (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K],
        ringKrullDim V = 1 → Function.Surjective (algebraMap k (ResidueField V)) →
          rationalRank V = r → HasPropertyM k V → ∀ a : K, (∀ b : K, b ^ p ≠ a) →
            HasBestPthPowerApproximation p V a →
            ∀ (L : Type u) [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L] (z : L),
              z ^ p = algebraMap K L a → Algebra.adjoin K {z} = ⊤ →
                ∀ W : ValuationSubring L, W.comap (algebraMap K L) = V → HasPropertyM k W

/-- **The form M of Target T7 in case D**: the statement `Singularity.PropertyMPthRootStep` for the elements `a` such that `A(a)` has no largest element in additive notation. Then the step is immediate. This is Volume 9, Problem 2.8.19 of the handbook for the property M (Theorem 11.8.7, statement 2). This is a definition of a proposition, not an axiom. It is solved by Theorem 7.14.1, part 1, with Theorem 5.1.1 for the tame fields, and proved in Lean for each `p` as `Singularity.T7OpenProblems.propertyMPthRootStepDefect_holds`. -/
def PropertyMPthRootStepDefect (p r : ℕ) : Prop :=
  ∀ (k K : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K],
    IsFunctionField k K → Algebra.trdeg k K = (r + 1 : ℕ) →
      ∀ (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K],
        ringKrullDim V = 1 → Function.Surjective (algebraMap k (ResidueField V)) →
          rationalRank V = r → HasPropertyM k V → ∀ a : K, (∀ b : K, b ^ p ≠ a) →
            ¬ HasBestPthPowerApproximation p V a →
            ∀ (L : Type u) [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L] (z : L),
              z ^ p = algebraMap K L a → Algebra.adjoin K {z} = ⊤ →
                ∀ W : ValuationSubring L, W.comap (algebraMap K L) = V → HasPropertyM k W

/-- **The ramified radical step keeps the property M** (Volume 9, Lemma 3.50.10 of the handbook for `ℓ = p`, with Proposition 3.50.7). In the setting of `Singularity.PropertyMPthRootStep`, let `g ∈ K` such that the value of `g` is not the value of a `p`-th power, that is `ν(g) ∉ pΓ` in additive notation. Let `L = K[z]` with `z ^ p = g`. If `K` has the property M, then `L` has the property M. The handbook proves Lemma 3.50.10 for good rings, and Proposition 3.50.7 says that a good ring is the same as the property M. This is a definition of a proposition, not an axiom. It is a result of the handbook with cited input. `Singularity.T7RadicalStepM.propertyMRamifiedRadicalStep` proves it for `p` prime. -/
def PropertyMRamifiedRadicalStep (p r : ℕ) : Prop :=
  ∀ (k K : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K],
    IsFunctionField k K → Algebra.trdeg k K = (r + 1 : ℕ) →
      ∀ (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K],
        ringKrullDim V = 1 → Function.Surjective (algebraMap k (ResidueField V)) →
          rationalRank V = r → HasPropertyM k V →
          ∀ g : K, (∀ b : K, V.valuation g ≠ V.valuation b ^ p) →
            ∀ (L : Type u) [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L] (z : L),
              z ^ p = algebraMap K L g → Algebra.adjoin K {z} = ⊤ →
                ∀ W : ValuationSubring L, W.comap (algebraMap K L) = V → HasPropertyM k W

/-- **The form M of Target T7 in cell 3**: the statement `Singularity.PropertyMPthRootStep` for the valuations `V` whose value group is finitely generated. This is a definition of a proposition, not an axiom. It is proved for a prime `p` (`Singularity.T7PropertyMStep.propertyM_pthRootStep_finitelyGenerated`). -/
def PropertyMPthRootStepFinitelyGenerated (p r : ℕ) : Prop :=
  ∀ (k K : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K],
    IsFunctionField k K → Algebra.trdeg k K = (r + 1 : ℕ) →
      ∀ (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K],
        ringKrullDim V = 1 → Function.Surjective (algebraMap k (ResidueField V)) →
          Module.Finite ℤ (Additive V.ValueGroupˣ) → rationalRank V = r → HasPropertyM k V →
          ∀ a : K, (∀ b : K, b ^ p ≠ a) →
            ∀ (L : Type u) [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L] (z : L),
              z ^ p = algebraMap K L a → Algebra.adjoin K {z} = ⊤ →
                ∀ W : ValuationSubring L, W.comap (algebraMap K L) = V → HasPropertyM k W

end Statements

namespace T7PropertyMStep

section Residue

variable {k F : Type*} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]

/-- **A residue is a `p`-th power of a constant.** Let the residue field of `V` be `k`, with `k` algebraically closed, and let `n > 0`. Each `y` with `v(y) ≤ 1` has `d ∈ k` with `v(y - d ^ n) < 1`. The residue of `y` is the image of some `c ∈ k`, and `c = d ^ n`. -/
theorem exists_valuation_sub_algebraMap_pow_lt_one (V : ValuationSubring F) [Algebra k V]
    [IsScalarTower k V F] (hsurj : Function.Surjective (algebraMap k (ResidueField V))) {n : ℕ}
    (hn : 0 < n) {y : F} (hy : V.valuation y ≤ 1) :
    ∃ d : k, V.valuation (y - algebraMap k F d ^ n) < 1 := by
  have hyV : y ∈ V := (V.valuation_le_one_iff y).1 hy
  obtain ⟨c, hc⟩ := hsurj (residue V ⟨y, hyV⟩)
  obtain ⟨d, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c hn
  refine ⟨d, ?_⟩
  have hmem : (⟨y, hyV⟩ - algebraMap k V (d ^ n) : V) ∈ maximalIdeal V := by
    rw [← residue_eq_zero_iff, map_sub, ← hc, IsScalarTower.algebraMap_apply k V (ResidueField V),
      ResidueField.algebraMap_eq, sub_self]
  have h := (V.valuation_lt_one_iff _).mp hmem
  rw [IsScalarTower.algebraMap_apply k V F, ← map_pow, ← map_pow]
  exact h

/-- **The residue field `k` is perfect, in the form `hres`.** Let the residue field of `V` be `k`, with `k` algebraically closed. Let `E` be a field between `k` and `F`, with the restriction `v` of the valuation of `V`. Then each `y ∈ E` with `v(y) ≤ 1` has `s ∈ E` with `v(s) ≤ 1` and `v(y - s ^ n) < 1`. This is the hypothesis `hres` of `Singularity/Valuation/Temkin/PthPowerApproximation.lean`. -/
theorem exists_pow_approx_of_surjective {E : Type*} [Field E] [Algebra k E] [Algebra E F]
    [IsScalarTower k E F] (V : ValuationSubring F) [Algebra k V] [IsScalarTower k V F]
    (hsurj : Function.Surjective (algebraMap k (ResidueField V))) {n : ℕ} (hn : 0 < n) (y : E)
    (hy : V.valuation.comap (algebraMap E F) y ≤ 1) :
    ∃ s : E, V.valuation.comap (algebraMap E F) s ≤ 1 ∧
      V.valuation.comap (algebraMap E F) (y - s ^ n) < 1 := by
  obtain ⟨d, hd⟩ := exists_valuation_sub_algebraMap_pow_lt_one V hsurj hn hy
  refine ⟨algebraMap k E d, ?_, ?_⟩
  · rw [Valuation.comap_apply, ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply k V F]
    exact V.valuation_le_one _
  · rwa [Valuation.comap_apply, map_sub, map_pow, ← IsScalarTower.algebraMap_apply]

end Residue

section Ramified

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- **A shift of the root generates the same algebra.** If `K[z] = L`, then `K[z - h] = L` for each `h ∈ K`. -/
theorem adjoin_sub_algebraMap_eq_top {z : L} (hL : Algebra.adjoin K {z} = ⊤) (h : K) :
    Algebra.adjoin K {z - algebraMap K L h} = ⊤ := by
  rw [eq_top_iff, ← hL]
  refine Algebra.adjoin_le (Set.singleton_subset_iff.2 ?_)
  simpa using add_mem (Algebra.subset_adjoin (Set.mem_singleton _))
    (Subalgebra.algebraMap_mem (Algebra.adjoin K {z - algebraMap K L h}) h)

end Ramified

/-- **Case R keeps the property M** (A5, first part; Volume 9, Proposition 11.8.3 of the handbook, which is Proposition 2.8.17, part 3, for the property M). The ramified radical step `Singularity.PropertyMRamifiedRadicalStep p r` gives the statement `Singularity.PropertyMPthRootStepRamified p r`. Let `h` give the largest value `v(a - h ^ p)`, and put `g = a - h ^ p` and `z' = z - h`. Then `z' ^ p = g`, `K[z'] = K[z]`, and `v(g)` is not the value of a `p`-th power, because the residue field `k` is perfect. -/
theorem propertyM_pthRootStep_ramified (p r : ℕ) [hp : Fact p.Prime]
    (h : PropertyMRamifiedRadicalStep.{u} p r) : PropertyMPthRootStepRamified.{u} p r := by
  intro k K _ _ _ _ _ hK htr V _ _ hV hres hr hM a ha hR L _ _ _ _ z hz hL W hW
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have : CharP L p := charP_of_injective_algebraMap (algebraMap k L).injective p
  obtain ⟨h₀, hmax⟩ := hR
  have hres' : ∀ y : K, V.valuation y ≤ 1 →
      ∃ s : K, V.valuation s ≤ 1 ∧ V.valuation (y - s ^ p) < 1 :=
    exists_pow_approx_of_surjective (E := K) V hres hp.out.pos
  have hval : ∀ b : K, V.valuation (a - h₀ ^ p) ≠ V.valuation b ^ p := by
    intro b
    rw [← map_pow]
    exact valuation_sub_pow_ne_of_isLeast V.valuation hres' hmax (fun e => ha h₀ e.symm) b
  refine h k K hK htr V hV hres hr hM (a - h₀ ^ p) hval L (z - algebraMap K L h₀) ?_
    (adjoin_sub_algebraMap_eq_top hL h₀) W hW
  rw [sub_pow_char, hz, map_sub, map_pow]

/-- **The two cases give the form M of Target T7.** Each element `a` is in case R or in case D, so the statements in case R and in case D give the statement `Singularity.PropertyMPthRootStep p r`. -/
theorem propertyMPthRootStep_of_cases {p r : ℕ} (hR : PropertyMPthRootStepRamified.{u} p r)
    (hD : PropertyMPthRootStepDefect.{u} p r) : PropertyMPthRootStep.{u} p r := by
  intro k K _ _ _ _ _ hK htr V _ _ hV hres hr hM a ha L _ _ _ _ z hz hL W hW
  by_cases hc : HasBestPthPowerApproximation p V a
  · exact hR k K hK htr V hV hres hr hM a ha hc L z hz hL W hW
  · exact hD k K hK htr V hV hres hr hM a ha hc L z hz hL W hW

/-- **The form M of Target T7 is the step of case D** (Volume 9, Theorem 11.8.7 of the handbook, statements 1 and 2). Given the ramified radical step `Singularity.PropertyMRamifiedRadicalStep p r`, the form M of Target T7 holds if and only if it holds in case D. Case R adds nothing. -/
theorem propertyMPthRootStep_iff_defect (p r : ℕ) [Fact p.Prime]
    (h : PropertyMRamifiedRadicalStep.{u} p r) :
    PropertyMPthRootStep.{u} p r ↔ PropertyMPthRootStepDefect.{u} p r := by
  refine ⟨fun hM => ?_, propertyMPthRootStep_of_cases (propertyM_pthRootStep_ramified p r h)⟩
  intro k K _ _ _ _ _ hK htr V _ _ hV hres hr hMV a ha _ L _ _ _ _ z hz hL W hW
  exact hM k K hK htr V hV hres hr hMV a ha L z hz hL W hW

/-- **The form M of Target T7 in cell 3** (A5, second part; Volume 9, Theorem 11.8.8, part 1 of the handbook). For a prime `p` and each `r`, the statement `Singularity.PropertyMPthRootStepFinitelyGenerated p r` holds. Let `L = K(z)` with `z ^ p = a`, and let `W` be the valuation subring of `L` over `V`. Then `L` is a function field of transcendence degree `r + 1`, and `W` has rank 1, residue field `k` and a finitely generated value group of rational rank `r` (`Singularity.T7ClassClosure`). So the property M of Target T1 (`Singularity.T1PropertyM.propertyMDefectOneFinitelyGenerated_holds`) gives the property M of `W`. The hypothesis that `V` has the property M is not used. In particular Problem 2.8.19 holds in the form M when the value group is finitely generated. -/
theorem propertyM_pthRootStep_finitelyGenerated (p r : ℕ) [hp : Fact p.Prime] :
    PropertyMPthRootStepFinitelyGenerated.{u} p r := by
  intro k K _ _ _ _ _ hK htr V _ _ hV hres hfg hr _ a _ L _ _ _ _ z hz hL W hW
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
  exact T1PropertyM.propertyMDefectOneFinitelyGenerated_holds p r k L
    (T7ClassClosure.isFunctionField_of_finiteDimensional hK)
    ((trdeg_eq_of_finiteDimensional (K := K)).trans htr) W
    ((T7ClassClosure.ringKrullDim_eq_of_pow_mem hq hW).trans hV)
    (T7ClassClosure.surjective_algebraMap_residueField_of_pow_mem hq hW hres)
    (T7ClassClosure.module_finite_valueGroup_of_pow_mem hq hW hfg)
    ((T7ClassClosure.rationalRank_eq_of_pow_mem hq hW).trans hr)

/-- **The form M of Target T7 in case D and cell 3.** For a prime `p`, Problem 2.8.19 of the handbook holds in the form M when the value group is finitely generated. This is the case D part of `propertyM_pthRootStep_finitelyGenerated`. -/
theorem propertyM_pthRootStepDefect_finitelyGenerated (p r : ℕ) [Fact p.Prime] :
    ∀ (k K : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K],
      IsFunctionField k K → Algebra.trdeg k K = (r + 1 : ℕ) →
        ∀ (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K],
          ringKrullDim V = 1 → Function.Surjective (algebraMap k (ResidueField V)) →
            Module.Finite ℤ (Additive V.ValueGroupˣ) → rationalRank V = r → HasPropertyM k V →
            ∀ a : K, (∀ b : K, b ^ p ≠ a) → ¬ HasBestPthPowerApproximation p V a →
              ∀ (L : Type u) [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L] (z : L),
                z ^ p = algebraMap K L a → Algebra.adjoin K {z} = ⊤ →
                  ∀ W : ValuationSubring L, W.comap (algebraMap K L) = V → HasPropertyM k W := by
  intro k K _ _ _ _ _ hK htr V _ _ hV hres hfg hr hM a ha _ L _ _ _ _ z hz hL W hW
  exact propertyM_pthRootStep_finitelyGenerated p r k K hK htr V hV hres hfg hr hM a ha L z hz hL
    W hW

section RationalBase

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

/-- **Values generated by finitely many elements.** If each value of `F` is a product of powers of the values of `u_1, ..., u_r`, and the `u_i` are not zero, then the value group of `V` is finitely generated. -/
theorem module_finite_valueGroup_of_generators (V : ValuationSubring F) {r : ℕ} {u : Fin r → F}
    (hu0 : ∀ i, u i ≠ 0)
    (hu : ∀ y : F, y ≠ 0 → ∃ n : Fin r → ℤ, V.valuation y = ∏ i, V.valuation (u i) ^ n i) :
    Module.Finite ℤ (Additive V.ValueGroupˣ) := by
  set g : Fin r → Additive V.ValueGroupˣ := fun i =>
    Additive.ofMul (Units.mk0 (V.valuation (u i)) ((V.valuation.ne_zero_iff).2 (hu0 i)))
  refine ⟨(Submodule.fg_def.2 ⟨Set.range g, Set.finite_range g, ?_⟩)⟩
  refine eq_top_iff.2 fun γ _ => ?_
  obtain ⟨y, hy⟩ := V.valuation_surjective (Additive.toMul γ : V.ValueGroupˣ)
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact (Additive.toMul γ).ne_zero (by rw [← hy, map_zero])
  obtain ⟨n, hn⟩ := hu y hy0
  have hγ : γ = ∑ i, n i • g i := by
    apply Additive.toMul.injective
    apply Units.ext
    rw [toMul_sum, Units.coe_prod, ← hy, hn]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [toMul_zsmul, Units.val_zpow_eq_zpow_val]
    rfl
  rw [hγ]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- **Case D over a rational base** (B7, second part; Volume 9, Proposition 11.8.6 of the handbook, which is Proposition 2.8.18, for the property M). Let `F` be a function field over `k` of transcendence degree `r + 1`, and let `V` be a valuation of `F/k` of rank 1 with residue field `k` and rational rank `r`. Let `u_1, ..., u_r ∈ F` be nonzero such that each value of `F` is a product of powers of the values of the `u_i`, that is `Γ_F = ⊕ ℤ ν(u_i)`. Let `x, θ ∈ F` and `E = k(u, x)`, with `θ ^ p ∈ E` not a `p`-th power in `E`. Then:

* the step `E(θ)/E` is in case D: `A(θ ^ p)` has no largest element over `E`;
* `F` has the property M for `V`;
* `V` has local uniformization.

Case D: each value of `F` is a value of `E`, and in case R the element `θ - h` for a best approximation `h ∈ E` has a value that is not a value of `E`. The value group of `F` is finitely generated, so Target T1 for the property M gives the property M of `F`. The proof does not use Volume 5, Theorem 4.8.6, and it does not give a good ring. -/
theorem propertyM_pthRootStep_rationalBase (p r : ℕ) [hp : Fact p.Prime] [IsAlgClosed k]
    [CharP k p] (hF : IsFunctionField k F) (htr : Algebra.trdeg k F = (r + 1 : ℕ))
    (V : ValuationSubring F) [Algebra k V] [IsScalarTower k V F] (hV : ringKrullDim V = 1)
    (hres : Function.Surjective (algebraMap k (ResidueField V))) (hr : rationalRank V = r)
    (u : Fin r → F) (hu0 : ∀ i, u i ≠ 0)
    (hu : ∀ y : F, y ≠ 0 → ∃ n : Fin r → ℤ, V.valuation y = ∏ i, V.valuation (u i) ^ n i)
    (x θ : F) (hθ : θ ^ p ∈ IntermediateField.adjoin k (insert x (Set.range u)))
    (hθp : ∀ b ∈ IntermediateField.adjoin k (insert x (Set.range u)), b ^ p ≠ θ ^ p) :
    ¬ HasBestPthPowerApproximation p
        (V.comap (algebraMap (IntermediateField.adjoin k (insert x (Set.range u))) F))
        ⟨θ ^ p, hθ⟩ ∧
      HasPropertyM k V ∧ HasLocalUniformization k V := by
  set E := IntermediateField.adjoin k (insert x (Set.range u)) with hE
  have : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
  have : CharP E p := charP_of_injective_algebraMap (algebraMap k E).injective p
  have hM : HasPropertyM k V := T1PropertyM.propertyMDefectOneFinitelyGenerated_holds p r k F hF
    htr V hV hres (module_finite_valueGroup_of_generators V hu0 hu) hr
  refine ⟨fun hR => ?_, hM, hasLocalUniformization_of_hasPropertyM hM⟩
  rw [hasBestPthPowerApproximation_comap_iff] at hR
  obtain ⟨h₀, hmax⟩ := hR
  set v := V.valuation.comap (algebraMap E F) with hv
  have hres' := exists_pow_approx_of_surjective (E := E) V hres hp.out.pos
  have hne : (⟨θ ^ p, hθ⟩ : E) ≠ h₀ ^ p := fun e => hθp h₀ h₀.2 (congrArg Subtype.val e).symm
  have hθ' : θ ^ p = algebraMap E F ⟨θ ^ p, hθ⟩ := rfl
  have hdiff : θ - algebraMap E F h₀ ≠ 0 := by
    intro e
    apply hne
    apply Subtype.ext
    rw [sub_eq_zero] at e
    change θ ^ p = (h₀ : F) ^ p
    rw [e]
    rfl
  obtain ⟨n, hn⟩ := hu _ hdiff
  have hmem : ∀ i, u i ∈ E := fun i =>
    IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  refine valuation_sub_algebraMap_ne_of_isLeast v V.valuation hres' (fun _ => rfl) hθ'
    (fun h' => hmax h') hne (∏ i, (⟨u i, hmem i⟩ : E) ^ n i) ?_
  rw [hn, hv, Valuation.comap_apply, map_prod, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_zpow₀, map_zpow₀]
  rfl

end RationalBase

end T7PropertyMStep

end Singularity
