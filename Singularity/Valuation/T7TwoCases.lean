/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
import Mathlib.GroupTheory.ArchimedeanDensely
import Singularity.Threefold.InseparableStep.PurelyInseparableStepStatement
import Singularity.Valuation.Extension.Defect
import Singularity.Valuation.T1HenselizationDense
import Singularity.Valuation.Temkin.PthRootExtension

/-!
# The two cases of one purely inseparable step (Target T7, Level 2)

This file is part of the Lean plan for Target T7 of the milestone S14 (issue #685, Level 2, boxes B2.2, B2.3 and B2.4). Target T7 adjoins to a valued field `K` of characteristic `p` a `p`-th root `θ` of an element `a ∈ K` that is not a `p`-th power. Let `A(a)` be the set of the values `v(a - h ^ p)` for `h ∈ K`. The step is in case R if `A(a)` has a largest element in additive notation (`Singularity.HasBestPthPowerApproximation`), and in case D if it has no largest element. This file proves Volume 9, Theorem 2.8.6, parts 2 to 4, and Lemma 2.8.7 of the handbook (Section 11.3: Theorem 11.3.6 and Lemma 11.3.7). Part 1 is `Singularity.valuation_sub_pow_ne_of_isLeast` and `Singularity.relIndex_valueGroup_eq_of_isLeast`.

The statements use the frame of `Singularity/Valuation/Extension/Defect.lean`. Let `Ω` be a field of characteristic `p` with a valuation subring `V`, let `K` be a subfield of `Ω`, and let `θ ∈ Ω` with `θ ^ p = a ∈ K`. The step is the subfield `L = K(θ)` of `Ω`, that is `(IntermediateField.adjoin K {θ}).toSubfield`. The valuation of `K` and of `L` is the restriction of the valuation of `V`. The numbers `e`, `f` and `d` of the step are `Singularity.Valuation.ramificationIndex V K L`, `Singularity.Valuation.residueDegree V K L` and `Singularity.Valuation.defect V K L`. The step is immediate if `e = f = 1`. Case R for `K` is `HasBestPthPowerApproximation p (V.comap K.subtype) ⟨a, ha⟩`. The rank one hypothesis is `[MulArchimedean V.ValueGroup]`. The perfect residue field of `K` is the hypothesis `hres` in the elementary form of `Singularity/Valuation/Temkin/PthPowerApproximation.lean`: each `u ∈ K` with `v(u) ≤ 1` is a `p`-th power of an element of `K` modulo the maximal ideal.

## Main results

* `Singularity.hasBestPthPowerApproximation_comap_iff` and `Singularity.hasBestPthPowerApproximation_subtype_iff`: case R for a restriction of `V`, in terms of the values of `V`.
* `Singularity.relfinrank_adjoin_eq_of_pow_eq`: if `a` is not a `p`-th power in `K`, then `[K(θ) : K] = p`.
* `Singularity.isImmediate_adjoin_of_not_hasBestPthPowerApproximation`: **B2.2**, in case D the step is immediate (Theorem 2.8.6, part 2).
* `Singularity.ramificationIndex_adjoin_eq_of_hasBestPthPowerApproximation`: in case R, `e = p` and `f = 1` (Theorem 2.8.6, part 1, in the frame of the defect). This uses the fundamental inequality `e f ≤ p` and no rank hypothesis.
* `Singularity.residueDegree_adjoin_eq_one`: if the residue field of `K` is perfect, then `f = 1` in both cases (Lemma 11.3.4, part 1).
* `Singularity.hasBestPthPowerApproximation_iff_ramificationIndex_adjoin_eq` and `Singularity.hasBestPthPowerApproximation_iff_not_immediate`: **B2.3**, the step is in case R if and only if `e = p`, if and only if the step is not immediate (Theorem 2.8.6, part 3). So the case does not depend on the choice of `a` (`Singularity.hasBestPthPowerApproximation_iff_of_adjoin_eq`).
* `Singularity.defect_adjoin_eq_of_not_hasBestPthPowerApproximation`: **B2.4, part 4**, in case D the defect is `p`.
* `Singularity.mem_of_mem_henselization_of_pow_mem`: an element of the henselization of `F` whose `p`-th power lies in `F` lies in `F` (Lemma 11.3.7, Step 1).
* `Singularity.not_hasBestPthPowerApproximation_henselization`: **B2.4, Lemma 2.8.7**, case D passes from `F` to its henselization `F^h`.
* `Singularity.defect_henselization_adjoin_eq`: in case D, the step `F^h(θ)/F^h` is immediate of degree `p`, and its defect is `p`.

## The proof

Case D. By `Singularity.exists_valuation_sub_algebraMap_lt_of_mem_adjoin` (Theorem 11.3.6, part 2, proved with a Newton iteration in `Singularity/Valuation/Temkin/PthRootImmediate.lean`), each nonzero `y ∈ K(θ)` has `c ∈ K` with `v(y - c) < v(y)`. So `v(y) = v(c)`, and if `v(y) = 1` the residue of `y` is the residue of `c`. This gives `e = f = 1`. The polynomial `X ^ p - a` is irreducible over `K`, because `a` is not a `p`-th power (`X_pow_sub_C_irreducible_of_prime`), so `[K(θ) : K] = p` and `d = p / (e f) = p`.

Case R. Let `h` be a best approximation and `t = v(θ - h)`. Then `t ^ p = v(a - h ^ p)` is a value of `K`, and `t` is not a value of `K` (`Singularity.valuation_sub_algebraMap_ne_of_isLeast`). So the class of `t` in the quotient of the value group of `L` by the value group of `K` has the order `p`, and `p` divides `e`. The fundamental inequality `e f ≤ [L : K] = p` (`Singularity.Valuation.ramificationIndex_mul_residueDegree_le`) then gives `e = p` and `f = 1`. The equivalences of B2.3 follow from the two cases.

The henselization. Let `Ω` be algebraically closed, let `F` be an intermediate field of `Ω/k`, and let `F^h` be its henselization (`Singularity.henselization`). Step 1: `F^h` is separable over `F`, and an element `g` with `g ^ p ∈ F` is purely inseparable over `F`, so `g ∈ F` (`separableClosure_inf_perfectClosure`). Step 3: assume that `g ∈ F^h` gives the largest value `γ = v(a - g ^ p)` over `F^h`. By Step 1 and case D over `F`, `a ≠ g ^ p`. Let `y ∈ Ω` with `y ^ p = a - g ^ p`. The field `F` is dense in `F^h` (`Singularity.exists_valuation_sub_lt_of_mem_henselization`), so there is `c ∈ F` with `v(g - c) < v(y)`. Then `v(g ^ p - c ^ p) = v(g - c) ^ p < γ`, so `v(a - c ^ p) = γ`, and `c` is a best approximation over `F`. This contradicts case D over `F`. Step 4 is the result of case D over `F^h`.

## What is not proved

* The frame is a field `Ω` that contains `K(θ)`. The value group and the residue field of `K(θ)` are the subgroup and the subfield of those of `V` (`Singularity.UnionLevels.valueGroup` and `Singularity.UnionLevels.residueSubfield`). Since `K(θ)/K` is purely inseparable, `V ∩ K(θ)` is the only valuation ring of `K(θ)` over `V ∩ K`. So `e`, `f` and `d` do not depend on `V`, and the defect is the defect of Volume 3, Definition 3.2.1. For this reason part 4 has no hypothesis that `K` is henselian. The handbook assumes it only to name the defect.
* The henselization part needs an algebraically closed `Ω`, because `Singularity.henselization` is built inside such a field.
* The case R statements need the perfect residue field (`hres`), as in the handbook. The case D statements do not need it.
* Corollary 11.3.8 (the cases along a tower) is not proved here.
* Target T7 is not proved in case R or in case D. Local uniformization in characteristic `p` in dimension 4 or more is open. This file does not prove it.

## References

* The handbook, Volume 9, Section 2.8 (Theorem 2.8.6 and Lemma 2.8.7), and Section 11.3 (Theorem 11.3.6 and Lemma 11.3.7).
* The handbook, Volume 5, Chapter 4, Section 4.6 (Theorem 4.6.6 and Corollary 4.6.7).
* I. Kaplansky, Maximal fields with valuations, Duke Math. J. 9 (1942).
* F.-V. Kuhlmann, Valuation Theory, book in preparation.
-/

open Polynomial

namespace Singularity

section Comap

variable {F Ω : Type*} [Field F] [Field Ω]

/-- **Case R for a restriction.** Let `φ : F → Ω` be a field map and `V` a valuation subring of `Ω`. The element `a ∈ F` is in case R for the restriction of `V` to `F` if and only if there is `h ∈ F` with `v(φ a - φ h ^ p) ≤ v(φ a - φ h' ^ p)` for each `h' ∈ F`, where `v` is the valuation of `V`. -/
theorem hasBestPthPowerApproximation_comap_iff (p : ℕ) (V : ValuationSubring Ω) (φ : F →+* Ω)
    (a : F) :
    HasBestPthPowerApproximation p (V.comap φ) a ↔
      ∃ h : F, ∀ h' : F, V.valuation (φ a - φ h ^ p) ≤ V.valuation (φ a - φ h' ^ p) := by
  unfold HasBestPthPowerApproximation
  refine exists_congr fun h => forall_congr' fun h' => ?_
  rw [T1DescentAssembly.valuation_le_iff_of_comap_eq rfl, φ.map_sub, φ.map_sub, φ.map_pow, φ.map_pow]

/-- **Case R for a subfield.** Let `K` be a subfield of `Ω` and `a ∈ K`. Then `a` is in case R for the restriction of `V` to `K` if and only if there is `h ∈ K` with `v(a - h ^ p) ≤ v(a - h' ^ p)` for each `h' ∈ K`. -/
theorem hasBestPthPowerApproximation_subtype_iff {p : ℕ} {V : ValuationSubring Ω}
    {K : Subfield Ω} {a : Ω} (ha : a ∈ K) :
    HasBestPthPowerApproximation p (V.comap K.subtype) ⟨a, ha⟩ ↔
      ∃ h ∈ K, ∀ h' ∈ K, V.valuation (a - h ^ p) ≤ V.valuation (a - h' ^ p) := by
  rw [hasBestPthPowerApproximation_comap_iff]
  constructor
  · rintro ⟨h, hh⟩
    exact ⟨h, h.2, fun h' hh' => hh ⟨h', hh'⟩⟩
  · rintro ⟨h, hK, hh⟩
    exact ⟨⟨h, hK⟩, fun h' => hh h' h'.2⟩

end Comap

section Adjoin

variable {Ω : Type*} [Field Ω] {p : ℕ} [Fact p.Prime] {K : Subfield Ω} {a θ : Ω}

/-- The field `K(θ)` contains `K`. -/
theorem le_adjoin_toSubfield (K : Subfield Ω) (θ : Ω) :
    K ≤ (IntermediateField.adjoin K {θ}).toSubfield := fun x hx =>
  (IntermediateField.adjoin K {θ}).algebraMap_mem ⟨x, hx⟩

/-- A `p`-th root of an element of `K` is integral over `K`. -/
theorem isIntegral_of_pow_eq (ha : a ∈ K) (hθ : θ ^ p = a) : IsIntegral K θ := by
  refine ⟨X ^ p - C ⟨a, ha⟩, monic_X_pow_sub_C _ (Fact.out : p.Prime).ne_zero, ?_⟩
  rw [eval₂_sub, eval₂_X_pow, eval₂_C, hθ]
  exact sub_self a

/-- Each element of `K(θ)` lies in `K[θ]`, if `θ ^ p ∈ K`. -/
theorem mem_algebra_adjoin_of_pow_eq (ha : a ∈ K) (hθ : θ ^ p = a) {y : Ω}
    (hy : y ∈ IntermediateField.adjoin K {θ}) : y ∈ Algebra.adjoin K {θ} := by
  rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
    (isIntegral_of_pow_eq ha hθ).isAlgebraic]
  exact hy

/-- **The degree of the step** (Lemma 11.3.1, part 1). If `θ ^ p = a ∈ K` and `a` is not a `p`-th power in `K`, then `[K(θ) : K] = p`. -/
theorem relfinrank_adjoin_eq_of_pow_eq (ha : a ∈ K) (hθ : θ ^ p = a)
    (hf : ∀ b ∈ K, b ^ p ≠ a) :
    K.relfinrank (IntermediateField.adjoin K {θ}).toSubfield = p := by
  have hp : p.Prime := Fact.out
  have hle := le_adjoin_toSubfield K θ
  have heq : Subfield.extendScalars hle = IntermediateField.adjoin K {θ} :=
    IntermediateField.toSubfield_injective (Subfield.extendScalars_toSubfield hle)
  have hirr : Irreducible (X ^ p - C (⟨a, ha⟩ : K)) :=
    X_pow_sub_C_irreducible_of_prime hp fun b hb => hf b b.2 (congrArg Subtype.val hb)
  have hmin : X ^ p - C (⟨a, ha⟩ : K) = minpoly K θ := by
    refine minpoly.eq_of_irreducible_of_monic hirr ?_ (monic_X_pow_sub_C _ hp.ne_zero)
    rw [map_sub, map_pow, aeval_X, aeval_C, hθ]
    exact sub_self a
  rw [Subfield.relfinrank_eq_finrank_of_le hle, heq,
    IntermediateField.adjoin.finrank (isIntegral_of_pow_eq ha hθ), ← hmin, natDegree_X_pow_sub_C]

end Adjoin

section CaseD

variable {Ω : Type*} [Field Ω] {V : ValuationSubring Ω} {p : ℕ} [Fact p.Prime] [CharP Ω p]
  {K : Subfield Ω} {a θ : Ω}

omit [Fact p.Prime] [CharP Ω p] in
/-- In case D the element `a` is not a `p`-th power in `K`. -/
theorem pow_ne_of_not_hasBestPthPowerApproximation (ha : a ∈ K)
    (hD : ¬ HasBestPthPowerApproximation p (V.comap K.subtype) ⟨a, ha⟩) :
    ∀ b ∈ K, b ^ p ≠ a := fun b hb hba =>
  ne_pow_of_not_hasBestPthPowerApproximation (V.comap K.subtype) hD ⟨b, hb⟩
    (Subtype.ext hba)

/-- **Case D: each element of `K(θ)` is approximated by `K`** (Theorem 11.3.6, part 2, in an elementary form). Let the value group of `V` be archimedean, let `θ ^ p = a ∈ K`, and let the step be in case D. Then each nonzero `y ∈ K(θ)` has `c ∈ K` with `v(y - c) < v(y)`. -/
theorem exists_valuation_sub_lt_of_not_hasBestPthPowerApproximation [MulArchimedean V.ValueGroup]
    (ha : a ∈ K) (hθ : θ ^ p = a)
    (hD : ¬ HasBestPthPowerApproximation p (V.comap K.subtype) ⟨a, ha⟩) {y : Ω}
    (hy : y ∈ IntermediateField.adjoin K {θ}) (hy0 : y ≠ 0) :
    ∃ c ∈ K, V.valuation (y - c) < V.valuation y := by
  have : CharP K p := inferInstance
  let v : Valuation K V.ValueGroup := V.valuation.comap K.subtype
  have hw : ∀ x : K, V.valuation (algebraMap K Ω x) = v x := fun _ => rfl
  have hθ' : θ ^ p = algebraMap K Ω ⟨a, ha⟩ := hθ
  have hno : ¬ ∃ h : K, ∀ h' : K, v (⟨a, ha⟩ - h ^ p) ≤ v (⟨a, ha⟩ - h' ^ p) := by
    rintro ⟨h, hh⟩
    exact hD ((hasBestPthPowerApproximation_comap_iff p V K.subtype _).2 ⟨h, fun h' => by
      simpa [v] using hh h'⟩)
  obtain ⟨c, hc⟩ := exists_valuation_sub_algebraMap_lt_of_mem_adjoin V.valuation hθ'
    (exists_valuation_sub_algebraMap_lt_of_not_exists v V.valuation hw hθ' hno)
    (mem_algebra_adjoin_of_pow_eq ha hθ hy) hy0
  exact ⟨c, c.2, hc⟩

/-- **Case D: the value group does not grow** (Theorem 11.3.6, part 2). Under the hypotheses of `exists_valuation_sub_lt_of_not_hasBestPthPowerApproximation`, the value group of `K(θ)` is the value group of `K`. -/
theorem valueGroup_adjoin_eq_of_not_hasBestPthPowerApproximation [MulArchimedean V.ValueGroup]
    (ha : a ∈ K) (hθ : θ ^ p = a)
    (hD : ¬ HasBestPthPowerApproximation p (V.comap K.subtype) ⟨a, ha⟩) :
    UnionLevels.valueGroup V (IntermediateField.adjoin K {θ}).toSubfield =
      UnionLevels.valueGroup V K := by
  refine le_antisymm ?_ (UnionLevels.valueGroup_mono (le_adjoin_toSubfield K θ))
  rintro g ⟨y, hy, hyg⟩
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [map_zero] at hyg
    exact Units.ne_zero _ hyg.symm
  obtain ⟨c, hc, hlt⟩ := exists_valuation_sub_lt_of_not_hasBestPthPowerApproximation ha hθ hD hy hy0
  refine ⟨c, hc, ?_⟩
  rw [← hyg]
  exact Valuation.map_eq_of_sub_lt _ (by rwa [Valuation.map_sub_swap])

/-- **B2.2, the value group: in case D, `e = 1`** (Theorem 11.3.6, part 2). -/
theorem ramificationIndex_adjoin_eq_one_of_not_hasBestPthPowerApproximation
    [MulArchimedean V.ValueGroup] (ha : a ∈ K) (hθ : θ ^ p = a)
    (hD : ¬ HasBestPthPowerApproximation p (V.comap K.subtype) ⟨a, ha⟩) :
    Valuation.ramificationIndex V K (IntermediateField.adjoin K {θ}).toSubfield = 1 :=
  AddSubgroup.relIndex_eq_one.mpr
    (valueGroup_adjoin_eq_of_not_hasBestPthPowerApproximation ha hθ hD).le

/-- **B2.2, the residue field: in case D, `f = 1`** (Theorem 11.3.6, part 2). The residue field of `K(θ)` is the residue field of `K`. This does not need a perfect residue field. -/
theorem residueDegree_adjoin_eq_one_of_not_hasBestPthPowerApproximation
    [MulArchimedean V.ValueGroup] (ha : a ∈ K) (hθ : θ ^ p = a)
    (hD : ¬ HasBestPthPowerApproximation p (V.comap K.subtype) ⟨a, ha⟩) :
    Valuation.residueDegree V K (IntermediateField.adjoin K {θ}).toSubfield = 1 := by
  have hres : UnionLevels.ResidueOver V K (IntermediateField.adjoin K {θ}).toSubfield := by
    intro y hy hy1
    have hy0 : y ≠ 0 := by
      rintro rfl
      rw [map_zero] at hy1
      exact zero_ne_one hy1
    obtain ⟨c, hc, hlt⟩ :=
      exists_valuation_sub_lt_of_not_hasBestPthPowerApproximation ha hθ hD hy hy0
    exact ⟨c, hc, hy1 ▸ hlt⟩
  exact Subfield.relfinrank_eq_one_iff.mpr (UnionLevels.residueSubfield_le_of_residueOver hres)

/-- **B2.2: in case D the step is immediate** (Volume 9, Theorem 2.8.6, part 2). Let the value group of `V` be archimedean, let `θ ^ p = a ∈ K`, and let `A(a)` have no largest element. Then `e(K(θ)/K) = 1` and `f(K(θ)/K) = 1`. -/
theorem isImmediate_adjoin_of_not_hasBestPthPowerApproximation [MulArchimedean V.ValueGroup]
    (ha : a ∈ K) (hθ : θ ^ p = a)
    (hD : ¬ HasBestPthPowerApproximation p (V.comap K.subtype) ⟨a, ha⟩) :
    Valuation.ramificationIndex V K (IntermediateField.adjoin K {θ}).toSubfield = 1 ∧
      Valuation.residueDegree V K (IntermediateField.adjoin K {θ}).toSubfield = 1 :=
  ⟨ramificationIndex_adjoin_eq_one_of_not_hasBestPthPowerApproximation ha hθ hD,
    residueDegree_adjoin_eq_one_of_not_hasBestPthPowerApproximation ha hθ hD⟩

/-- **B2.4, part 4: in case D the defect is `p`** (Volume 9, Theorem 2.8.6, part 4). Under the hypotheses of `isImmediate_adjoin_of_not_hasBestPthPowerApproximation`, the defect `d = [K(θ) : K] / (e f)` of the step is `p`. The handbook assumes that `K` is henselian. This is not needed here: `V ∩ K(θ)` is the only extension of `V ∩ K`, since the step is purely inseparable. -/
theorem defect_adjoin_eq_of_not_hasBestPthPowerApproximation [MulArchimedean V.ValueGroup]
    (ha : a ∈ K) (hθ : θ ^ p = a)
    (hD : ¬ HasBestPthPowerApproximation p (V.comap K.subtype) ⟨a, ha⟩) :
    Valuation.defect V K (IntermediateField.adjoin K {θ}).toSubfield = p := by
  obtain ⟨he, hf⟩ := isImmediate_adjoin_of_not_hasBestPthPowerApproximation ha hθ hD
  rw [Valuation.defect, he, hf,
    relfinrank_adjoin_eq_of_pow_eq ha hθ (pow_ne_of_not_hasBestPthPowerApproximation ha hD)]
  norm_num

end CaseD

section CaseR

variable {Ω : Type*} [Field Ω] {V : ValuationSubring Ω} {p : ℕ} [Fact p.Prime] [CharP Ω p]
  {K : Subfield Ω} {a θ : Ω}

/-- **Case R: `e = p` and `f = 1`** (Volume 9, Theorem 2.8.6, parts 1 and 3). Let the residue field of `K` be perfect, in the form `hres`, let `θ ^ p = a ∈ K` with `a` not a `p`-th power in `K`, and let `A(a)` have a largest element. Then `e(K(θ)/K) = p` and `f(K(θ)/K) = 1`. The class of `v(θ - h)` for a best approximation `h` has the order `p` modulo the value group of `K`, so `p` divides `e`, and the fundamental inequality `e f ≤ p` gives the rest. There is no rank hypothesis. -/
theorem ramificationIndex_adjoin_eq_of_hasBestPthPowerApproximation
    (hres : ∀ u ∈ K, V.valuation u ≤ 1 → ∃ r ∈ K, V.valuation r ≤ 1 ∧
      V.valuation (u - r ^ p) < 1)
    (ha : a ∈ K) (hθ : θ ^ p = a) (hf : ∀ b ∈ K, b ^ p ≠ a)
    (hR : HasBestPthPowerApproximation p (V.comap K.subtype) ⟨a, ha⟩) :
    Valuation.ramificationIndex V K (IntermediateField.adjoin K {θ}).toSubfield = p ∧
      Valuation.residueDegree V K (IntermediateField.adjoin K {θ}).toSubfield = 1 := by
  have hp : p.Prime := Fact.out
  have : CharP K p := inferInstance
  set L := (IntermediateField.adjoin K {θ}).toSubfield with hLdef
  have hle : K ≤ L := le_adjoin_toSubfield K θ
  have hdeg : K.relfinrank L = p := relfinrank_adjoin_eq_of_pow_eq ha hθ hf
  have hfin : K.relfinrank L ≠ 0 := by rw [hdeg]; exact hp.ne_zero
  obtain ⟨h, hK, hmax⟩ := (hasBestPthPowerApproximation_subtype_iff ha).1 hR
  let v : Valuation K V.ValueGroup := V.valuation.comap K.subtype
  have hw : ∀ x : K, V.valuation (algebraMap K Ω x) = v x := fun _ => rfl
  have hθ' : θ ^ p = algebraMap K Ω ⟨a, ha⟩ := hθ
  have hres' : ∀ u : K, v u ≤ 1 → ∃ r : K, v r ≤ 1 ∧ v (u - r ^ p) < 1 := by
    intro u hu
    obtain ⟨r, hr, hr1, hlt⟩ := hres u u.2 hu
    exact ⟨⟨r, hr⟩, hr1, hlt⟩
  have hmax' : ∀ h' : K, v (⟨a, ha⟩ - ⟨h, hK⟩ ^ p) ≤ v (⟨a, ha⟩ - h' ^ p) :=
    fun h' => hmax h' h'.2
  have hne : (⟨a, ha⟩ : K) ≠ ⟨h, hK⟩ ^ p := fun he => hf h hK (congrArg Subtype.val he).symm
  -- `t = v(θ - h)` is not a value of `K`, and `t ^ p` is a value of `K`.
  have hnot : ∀ x : K, V.valuation (θ - h) ≠ v x :=
    valuation_sub_algebraMap_ne_of_isLeast v V.valuation hres' hw hθ' hmax' hne
  have hpow : V.valuation (θ - h) ^ p = V.valuation (a - h ^ p) :=
    valuation_sub_algebraMap_pow v V.valuation hw hθ' ⟨h, hK⟩
  have ht0 : V.valuation (θ - h) ≠ 0 := by
    intro h0
    rw [h0, zero_pow hp.ne_zero, eq_comm, Valuation.zero_iff, sub_eq_zero] at hpow
    exact hf h hK hpow.symm
  have hmemL : θ - h ∈ L :=
    L.sub_mem (IntermediateField.subset_adjoin K {θ} rfl) (hle hK)
  set G := UnionLevels.valueGroup V L
  set H := UnionLevels.valueGroup V K
  set T : Additive V.ValueGroupˣ := Additive.ofMul (Units.mk0 _ ht0)
  have hT : T ∈ G := UnionLevels.ofMul_mem_valueGroup hmemL ht0
  set q : G ⧸ H.addSubgroupOf G := QuotientAddGroup.mk ⟨T, hT⟩
  have hq : addOrderOf q = p := by
    apply addOrderOf_eq_prime
    · rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
      refine ⟨a - h ^ p, K.sub_mem ha (K.pow_mem hK p), ?_⟩
      simp [T, toMul_nsmul, hpow]
    · rw [Ne, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
      rintro ⟨x, hx, hxT⟩
      refine hnot ⟨x, hx⟩ ?_
      show V.valuation (θ - h) = V.valuation x
      simpa [T] using hxT.symm
  have hdvd : p ∣ Valuation.ramificationIndex V K L := by
    rw [Valuation.ramificationIndex, AddSubgroup.relIndex, AddSubgroup.index, ← hq]
    exact addOrderOf_dvd_natCard q
  have he0 := Valuation.ramificationIndex_ne_zero (V := V) hle hfin
  have hf0 := Valuation.residueDegree_ne_zero (V := V) hle hfin
  have hineq := Valuation.ramificationIndex_mul_residueDegree_le (V := V) hle hfin
  rw [hdeg] at hineq
  have hpe : p ≤ Valuation.ramificationIndex V K L := Nat.le_of_dvd (Nat.pos_of_ne_zero he0) hdvd
  have he : Valuation.ramificationIndex V K L = p := by
    refine le_antisymm ?_ hpe
    calc Valuation.ramificationIndex V K L ≤ Valuation.ramificationIndex V K L *
          Valuation.residueDegree V K L := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hf0)
      _ ≤ p := hineq
  refine ⟨he, ?_⟩
  rw [he] at hineq
  have h1 : Valuation.residueDegree V K L ≤ 1 := by
    by_contra hlt
    have h2 := Nat.mul_le_mul_left p (show 2 ≤ Valuation.residueDegree V K L by omega)
    have := hp.pos
    omega
  omega

/-- **The residue field does not grow** (Lemma 11.3.4, part 1). Let the residue field of `K` be perfect, in the form `hres`, and let `θ ^ p = a ∈ K`. Then `f(K(θ)/K) = 1`. This holds in both cases and needs no rank hypothesis. -/
theorem residueDegree_adjoin_eq_one
    (hres : ∀ u ∈ K, V.valuation u ≤ 1 → ∃ r ∈ K, V.valuation r ≤ 1 ∧
      V.valuation (u - r ^ p) < 1)
    (ha : a ∈ K) (hθ : θ ^ p = a) :
    Valuation.residueDegree V K (IntermediateField.adjoin K {θ}).toSubfield = 1 := by
  have : CharP K p := inferInstance
  let v : Valuation K V.ValueGroup := V.valuation.comap K.subtype
  have hw : ∀ x : K, V.valuation (algebraMap K Ω x) = v x := fun _ => rfl
  have hθ' : θ ^ p = algebraMap K Ω ⟨a, ha⟩ := hθ
  have hres' : ∀ u : K, v u ≤ 1 → ∃ r : K, v r ≤ 1 ∧ v (u - r ^ p) < 1 := by
    intro u hu
    obtain ⟨r, hr, hr1, hlt⟩ := hres u u.2 hu
    exact ⟨⟨r, hr⟩, hr1, hlt⟩
  have hro : UnionLevels.ResidueOver V K (IntermediateField.adjoin K {θ}).toSubfield := by
    intro y hy hy1
    obtain ⟨r, -, hr⟩ := exists_valuation_sub_lt_one_of_mem_adjoin v V.valuation hres' hw hθ'
      (mem_algebra_adjoin_of_pow_eq ha hθ hy) hy1.le
    exact ⟨r, r.2, hr⟩
  exact Subfield.relfinrank_eq_one_iff.mpr (UnionLevels.residueSubfield_le_of_residueOver hro)

/-- **B2.3: case R if and only if `e = p`** (Volume 9, Theorem 2.8.6, part 3). Let the value group of `V` be archimedean, let the residue field of `K` be perfect, and let `θ ^ p = a ∈ K` with `a` not a `p`-th power in `K`. Then `A(a)` has a largest element if and only if `e(K(θ)/K) = p`. -/
theorem hasBestPthPowerApproximation_iff_ramificationIndex_adjoin_eq
    [MulArchimedean V.ValueGroup]
    (hres : ∀ u ∈ K, V.valuation u ≤ 1 → ∃ r ∈ K, V.valuation r ≤ 1 ∧
      V.valuation (u - r ^ p) < 1)
    (ha : a ∈ K) (hθ : θ ^ p = a) (hf : ∀ b ∈ K, b ^ p ≠ a) :
    HasBestPthPowerApproximation p (V.comap K.subtype) ⟨a, ha⟩ ↔
      Valuation.ramificationIndex V K (IntermediateField.adjoin K {θ}).toSubfield = p := by
  refine ⟨fun hR => (ramificationIndex_adjoin_eq_of_hasBestPthPowerApproximation hres ha hθ hf
    hR).1, fun he => ?_⟩
  by_contra hD
  rw [ramificationIndex_adjoin_eq_one_of_not_hasBestPthPowerApproximation ha hθ hD] at he
  exact (Fact.out : p.Prime).one_lt.ne he

/-- **B2.3: case R if and only if the step is not immediate** (Volume 9, Theorem 2.8.6, part 3). Under the hypotheses of `hasBestPthPowerApproximation_iff_ramificationIndex_adjoin_eq`, `A(a)` has a largest element if and only if `K(θ)/K` is not immediate. So the case depends only on the valued field extension `K(θ)/K`. -/
theorem hasBestPthPowerApproximation_iff_not_immediate [MulArchimedean V.ValueGroup]
    (hres : ∀ u ∈ K, V.valuation u ≤ 1 → ∃ r ∈ K, V.valuation r ≤ 1 ∧
      V.valuation (u - r ^ p) < 1)
    (ha : a ∈ K) (hθ : θ ^ p = a) (hf : ∀ b ∈ K, b ^ p ≠ a) :
    HasBestPthPowerApproximation p (V.comap K.subtype) ⟨a, ha⟩ ↔
      ¬ (Valuation.ramificationIndex V K (IntermediateField.adjoin K {θ}).toSubfield = 1 ∧
        Valuation.residueDegree V K (IntermediateField.adjoin K {θ}).toSubfield = 1) := by
  constructor
  · intro hR himm
    rw [(ramificationIndex_adjoin_eq_of_hasBestPthPowerApproximation hres ha hθ hf hR).1] at himm
    exact (Fact.out : p.Prime).one_lt.ne' himm.1
  · intro hnot
    by_contra hD
    exact hnot (isImmediate_adjoin_of_not_hasBestPthPowerApproximation ha hθ hD)

/-- **B2.3: the case does not depend on the choice of `a`** (Volume 9, Theorem 2.8.6, part 3). Let `θ ^ p = a` and `θ' ^ p = a'` with `a, a' ∈ K` not `p`-th powers in `K`, and let `K(θ) = K(θ')`. Under the hypotheses of `hasBestPthPowerApproximation_iff_not_immediate`, `a` is in case R if and only if `a'` is in case R. -/
theorem hasBestPthPowerApproximation_iff_of_adjoin_eq [MulArchimedean V.ValueGroup]
    (hres : ∀ u ∈ K, V.valuation u ≤ 1 → ∃ r ∈ K, V.valuation r ≤ 1 ∧
      V.valuation (u - r ^ p) < 1)
    {a' θ' : Ω} (ha : a ∈ K) (hθ : θ ^ p = a) (hf : ∀ b ∈ K, b ^ p ≠ a) (ha' : a' ∈ K)
    (hθ' : θ' ^ p = a') (hf' : ∀ b ∈ K, b ^ p ≠ a')
    (heq : IntermediateField.adjoin K {θ} = IntermediateField.adjoin K {θ'}) :
    HasBestPthPowerApproximation p (V.comap K.subtype) ⟨a, ha⟩ ↔
      HasBestPthPowerApproximation p (V.comap K.subtype) ⟨a', ha'⟩ := by
  rw [hasBestPthPowerApproximation_iff_not_immediate hres ha hθ hf,
    hasBestPthPowerApproximation_iff_not_immediate hres ha' hθ' hf', heq]

/-- **The index `e` is `1` or `p`** (Lemma 11.3.4, part 2). Under the hypotheses of `hasBestPthPowerApproximation_iff_ramificationIndex_adjoin_eq`, `e(K(θ)/K)` is `1` (case D) or `p` (case R). -/
theorem ramificationIndex_adjoin_eq_one_or_eq [MulArchimedean V.ValueGroup]
    (hres : ∀ u ∈ K, V.valuation u ≤ 1 → ∃ r ∈ K, V.valuation r ≤ 1 ∧
      V.valuation (u - r ^ p) < 1)
    (ha : a ∈ K) (hθ : θ ^ p = a) (hf : ∀ b ∈ K, b ^ p ≠ a) :
    Valuation.ramificationIndex V K (IntermediateField.adjoin K {θ}).toSubfield = 1 ∨
      Valuation.ramificationIndex V K (IntermediateField.adjoin K {θ}).toSubfield = p := by
  by_cases hR : HasBestPthPowerApproximation p (V.comap K.subtype) ⟨a, ha⟩
  · exact Or.inr (ramificationIndex_adjoin_eq_of_hasBestPthPowerApproximation hres ha hθ hf hR).1
  · exact Or.inl (ramificationIndex_adjoin_eq_one_of_not_hasBestPthPowerApproximation ha hθ hR)

end CaseR

section Henselization

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] {p : ℕ} [Fact p.Prime] [CharP Ω p]

/-- **An archimedean value group in the form of the density theorem.** If the value group of `W` is archimedean, `w(e) < 1` and `y ≠ 0`, then `w(e) ^ n < w(y)` for some `n`. -/
theorem exists_valuation_pow_lt_of_mulArchimedean (W : ValuationSubring Ω)
    [MulArchimedean W.ValueGroup] {e y : Ω} (he : W.valuation e < 1) (hy : y ≠ 0) :
    ∃ n : ℕ, W.valuation e ^ n < W.valuation y := by
  have hy0 : W.valuation y ≠ 0 := (W.valuation.ne_zero_iff).2 hy
  exact exists_pow_lt₀ he (Units.mk0 _ hy0)

/-- **Lemma 11.3.7, Step 1.** Let `F^h` be the henselization of the intermediate field `F` of `Ω/k`. If `z ∈ F^h` and `z ^ p ∈ F`, then `z ∈ F`. The element `z` is separable over `F`, because `F^h` is in the separable closure of `F`, and it is purely inseparable over `F`. -/
theorem mem_of_mem_henselization_of_pow_mem (W : ValuationSubring Ω) (F : IntermediateField k Ω)
    {z : Ω} (hz : z ∈ henselization W.valuation F) (hzp : z ^ p ∈ F) : z ∈ F := by
  have hz' : z ∈ henselizationOver (F := F) W := by
    have h := hz
    rwa [henselization, IntermediateField.mem_restrictScalars,
      ValuationSubring.valuationSubring_valuation] at h
  have hsep : z ∈ separableClosure F Ω := henselizationOver_le_separableClosure W hz'
  have : ExpChar F p := inferInstance
  have hperf : z ∈ perfectClosure F Ω := by
    rw [mem_perfectClosure_iff_pow_mem p]
    exact ⟨1, ⟨⟨z ^ p, hzp⟩, by simp⟩⟩
  have hbot : z ∈ (⊥ : IntermediateField F Ω) := by
    rw [← separableClosure_inf_perfectClosure]
    exact ⟨hsep, hperf⟩
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hbot
  rw [← hc]
  exact c.2

variable [IsAlgClosed Ω] (W : ValuationSubring Ω) (F : IntermediateField k Ω) {a : Ω}

/-- The field `F` is in its henselization. -/
theorem toSubfield_le_henselization :
    F.toSubfield ≤ (henselization W.valuation F).toSubfield :=
  (isHenselizationIn_henselization W.valuation F).le

variable [MulArchimedean W.ValueGroup]

/-- **B2.4: case D passes to the henselization** (Volume 9, Lemma 2.8.7, Steps 1 to 3). Let `Ω` be algebraically closed, let the value group of `W` be archimedean, and let `F^h` be the henselization of the intermediate field `F` of `Ω/k`. If `a ∈ F` is in case D over `F`, then `a` is in case D over `F^h`: the set `{v(a - g ^ p) : g ∈ F^h}` has no largest element in additive notation. -/
theorem not_hasBestPthPowerApproximation_henselization (ha : a ∈ F)
    (hD : ¬ HasBestPthPowerApproximation p (W.comap F.toSubfield.subtype) ⟨a, ha⟩) :
    ¬ HasBestPthPowerApproximation p
      (W.comap (henselization W.valuation F).toSubfield.subtype)
      ⟨a, toSubfield_le_henselization W F ha⟩ := by
  have hp : p.Prime := Fact.out
  rw [hasBestPthPowerApproximation_subtype_iff] at hD ⊢
  rintro ⟨g, hg, hmax⟩
  -- Step 1: `a ≠ g ^ p`.
  have hne : a - g ^ p ≠ 0 := by
    intro h0
    rw [sub_eq_zero] at h0
    have hgF : g ∈ F := mem_of_mem_henselization_of_pow_mem W F hg (h0 ▸ ha)
    refine hD ⟨g, hgF, fun h' _ => ?_⟩
    rw [← h0, sub_self, map_zero]
    exact zero_le
  -- Step 3: an element of `F` near `g` is a best approximation over `F`.
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (a - g ^ p) hp.pos
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [zero_pow hp.ne_zero] at hy
    exact hne hy.symm
  obtain ⟨c, hcF, hc⟩ := exists_valuation_sub_lt_of_mem_henselization W
    (fun e y he hy => exists_valuation_pow_lt_of_mulArchimedean W he hy) F hg hy0
  have hlt : W.valuation (g ^ p - c ^ p) < W.valuation (a - g ^ p) := by
    rw [← sub_pow_char, map_pow, ← hy, map_pow]
    exact pow_lt_pow_left₀ hc zero_le hp.ne_zero
  have hval : W.valuation (a - c ^ p) = W.valuation (a - g ^ p) := by
    have : a - c ^ p = (a - g ^ p) + (g ^ p - c ^ p) := by ring
    rw [this, Valuation.map_add_eq_of_lt_left _ hlt]
  refine hD ⟨c, hcF, fun h' hh' => ?_⟩
  rw [hval]
  exact hmax h' (toSubfield_le_henselization W F hh')

/-- **B2.4: the step over the henselization** (Volume 9, Lemma 2.8.7). Under the hypotheses of `not_hasBestPthPowerApproximation_henselization`, let `θ ^ p = a`. Then `a` is not a `p`-th power in `F^h`, the step `F^h(θ)/F^h` has degree `p`, it is immediate, and its defect is `p`. -/
theorem defect_henselization_adjoin_eq (ha : a ∈ F)
    (hD : ¬ HasBestPthPowerApproximation p (W.comap F.toSubfield.subtype) ⟨a, ha⟩)
    {θ : Ω} (hθ : θ ^ p = a) :
    (∀ b ∈ (henselization W.valuation F).toSubfield, b ^ p ≠ a) ∧
      (henselization W.valuation F).toSubfield.relfinrank
        (IntermediateField.adjoin (henselization W.valuation F).toSubfield {θ}).toSubfield = p ∧
      Valuation.ramificationIndex W (henselization W.valuation F).toSubfield
        (IntermediateField.adjoin (henselization W.valuation F).toSubfield {θ}).toSubfield = 1 ∧
      Valuation.residueDegree W (henselization W.valuation F).toSubfield
        (IntermediateField.adjoin (henselization W.valuation F).toSubfield {θ}).toSubfield = 1 ∧
      Valuation.defect W (henselization W.valuation F).toSubfield
        (IntermediateField.adjoin (henselization W.valuation F).toSubfield {θ}).toSubfield = p := by
  have hDh := not_hasBestPthPowerApproximation_henselization W F ha hD
  have ha' := toSubfield_le_henselization W F ha
  have hpow := pow_ne_of_not_hasBestPthPowerApproximation ha' hDh
  exact ⟨hpow, relfinrank_adjoin_eq_of_pow_eq ha' hθ hpow,
    ramificationIndex_adjoin_eq_one_of_not_hasBestPthPowerApproximation ha' hθ hDh,
    residueDegree_adjoin_eq_one_of_not_hasBestPthPowerApproximation ha' hθ hDh,
    defect_adjoin_eq_of_not_hasBestPthPowerApproximation ha' hθ hDh⟩

end Henselization

end Singularity
