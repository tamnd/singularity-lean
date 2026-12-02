/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T2Perturbation
import Singularity.Valuation.T2UnionMaximal
import Singularity.Valuation.T1DominanceOffValue
import Singularity.Valuation.T1DominanceInputs

/-!
# One defect step over the union base for Target T2

This file is a step to Target T2 of the milestone HR2 (issue #580, item B6). It reduces the hypothesis `Singularity.T2Assembly.DefectStep` of `Singularity/Valuation/T2Assembly.lean` (Volume 9, Proposition 5.4.9 of the handbook) to three named hypotheses. Each hypothesis is one part of the dominant index theorem over a union base (Theorem 5.3.8, with the tie theorem 5.3.7 in its Case 1). The file proves all the other parts of Proposition 5.4.9. It also proves that the union base of `G' = n₀⁻¹G` is algebraically maximal (Lemma 5.4.1, part 3), with the method of kernel K1 (`Singularity/Valuation/T2UnionMaximal.lean`).

## The setting

Let `φ : G → Ωˣ` be the monomials of Lemma 3.55.11, let `n₀ ≥ 1` be prime to `p`, and let `ψ : G → Ωˣ` have `ψ(u) ^ n₀ = φ(u)`. So `ψ` gives the monomials of `G' = n₀⁻¹G` (Lemma 5.4.1, part 1). Let `B = unionBase k W ψ` be the union base of `G'`, let `θ₀` be a coordinate of `L` over `B` (`Singularity.T2Assembly.IsCoordinateOver`), and let `L(θ)/L` be an Artin-Schreier defect step (`Singularity.T1DescentAssembly.IsDefectStep`). Write `℘(x) = x^p - x`. A representative is a polynomial `f ∈ B[X]` with `f(θ₀) = ℘(θ - c)` for some `c ∈ L`. Write `β_j = w(f_j(θ₀))` for the values of the Hasse derivatives `f_j` of `f`. We use multiplicative notation: a smaller value means that two elements are nearer.

Proposition 5.4.9 gives `c ∈ L` and a representative `f` with the dominant index `J(f) = 1`. Then `θ - c` is a coordinate of `L(θ)` over `B`. As in `Singularity/Valuation/T1DefectStep.lean`, we write `J(f) = 1` in point form: `f_1(θ₀) ≠ 0`, and there is `a ∈ B` with `β_j w(θ₀ - a)^(j - 1) < β_1` for `2 ≤ j ≤ deg f`. This is the hypothesis of the swap `Singularity.mem_of_isHenselianIn_of_dominantIndex_one`.

## Main definitions

* `RootBaseMaximal p r`: the union base `B` of `G'` is algebraically maximal in `Ω` (Lemma 5.4.1, part 3, from Theorem 5.11.3 for the pair `(G', n₀⁻¹Γ)`). This statement is proved here (`rootBaseMaximal_holds`).
* `DominanceAtValue p r`: Theorem 5.3.8 for the instances where the greatest lower bound `ℓ` of the values `w(θ₀ - b)` with `b ∈ B` is the value of some `y₀ ∈ B`. The conclusion is strict linear dominance at `ℓ` (`Singularity.IsLinearlyDominant`).
* `CaseOneDichotomy p r`: the reduction, the components and Case 1 of the proof of Theorem 5.3.8 (with Theorem 5.3.7), off the values. There is a representative with `J(f) = 1` in point form, or with a distance at least `0` in point form.
* `CaseTwoOffValue p r`: Case 2 of the proof of Theorem 5.3.8 (Sub-cases 2a and 2b), off the values, where `ℓ = w(ϖ)` exists in the value group of `Ω`.
* `DominantRepresentative p r` and `DominanceOffValue p r`: the first part of Proposition 5.4.9, for all the instances and for the instances off the values. These are steps of the reduction. They are not hypotheses of the main theorem.

## Main results

* `rootBaseMaximal_holds`: the union base `h(k(ψ(G)))` of `G'` is algebraically maximal (Lemma 5.4.1, part 3). The general form is `isAlgebraicallyMaximalIn_unionBase_of_eq_one`: it needs only that a monomial `ψ(u)` of value `1` has `u = 1`.
* `isCoordinateOver_sup_of_dominant`: the second part of Proposition 5.4.9 over each base `B`. If `c` and `f` are as in `DominantRepresentative`, then `θ - c` is a coordinate of `L(θ)` over `B`.
* `transcendental_of_mem_henselization`: if `θ₀` lies in the henselization of `B(θ')`, then `θ'` is transcendental over `B`.
* `one_le_valuation_sub_of_isAlgebraicallyMaximalIn`: Lemma 4.2.30 (2) over an algebraically maximal base `B`. Then `w(℘(θ - c) - b) ≥ 1` for each `c ∈ L` and `b ∈ B`.
* `false_of_forall_lt`: off the values, a representative with a distance at least `0` gives a contradiction, under Case 2 for this instance.
* `exists_dominant_of_not_isGLB`: if `ℓ` does not exist in the value group of `Ω`, then the dichotomy of Case 1 and algebraic maximality give the dominant representative. Case 2 is not used.
* `defectStep_of_dominantRepresentative`: `DominantRepresentative p r` implies `Singularity.T2Assembly.DefectStep p r`.
* `dominantRepresentative_of_dominance`: `DominanceAtValue p r` and `DominanceOffValue p r` imply `DominantRepresentative p r`.
* `dominanceOffValue_of_cases`: `CaseOneDichotomy p r` and `CaseTwoOffValue p r` imply `DominanceOffValue p r`.
* `defectStep_of_cases`: the three named hypotheses `DominanceAtValue p r`, `CaseOneDichotomy p r` and `CaseTwoOffValue p r` imply `Singularity.T2Assembly.DefectStep p r`.

## The proof

The proof is the proof of `Singularity/Valuation/T1DefectStep.lean` and of `Singularity/Valuation/T1DominanceOffValue.lean`, with the union base `B` in place of the monomial base `k(z)^h` and with `IsCoordinateOver` in place of `IsCoordinate`. Put `θ' = θ - c` and `u = ℘(θ')`, so `u = f(θ₀) ∈ L`.

* The henselization (step (g) of the proof of Proposition 5.4.9). The field `L(θ)` contains `B` and `θ'`. It is henselian, because it is algebraic over the henselian field `L`. Let `E` be a henselian field that contains `B` and `θ'`. Then `f(θ₀) = ℘(θ') ∈ E`, and the swap gives `θ₀ ∈ E`. So `E` contains `L = B(θ₀)^h` and `θ = θ' + c`. Thus `L(θ) = B(θ')^h`.
* The transcendence. Suppose that `θ'` is algebraic over `B`. The element `θ₀` lies in `B(θ')^h`, which is separable algebraic over `B(θ')`. So `θ₀` is algebraic over `B`. This is false, because `θ₀` is a coordinate.
* The values and the residues. `L(θ)/L` and `L/B` are immediate, so `L(θ)/B` is immediate.
* The distance. The field `L` is henselian, `θ' ∉ L` and `℘(θ') ∈ L`. A conjugate of `θ'` over `L` gives `w(θ' - b) ≥ 1` for each `b ∈ L` (`Singularity.T1DefectStep.one_le_valuation_sub`). So the bound `y = 1` holds.
* Off the values. Let `f` be a representative with a distance at least `0`. If each index has a point with a weight smaller than `1`, then the Taylor formula gives `w(f(θ₀) - f(a)) < 1` with `f(a) ∈ B`. This is false by Lemma 4.2.30 (2), which follows from the algebraic maximality of `B`. So some index `j ≥ 1` is dangerous, and the greatest lower bound is `ℓ = w(ϖ)` with `ϖ^j f_j(θ₀) = 1`. If `j = 1`, then `ϖ ∈ L`, and `w(ϖ)` is a value of `B`, because `L/B` is immediate. This is false off the values. So `j ≥ 2`, and this is the situation that `CaseTwoOffValue` excludes.
* At the values. The conclusion of `DominanceAtValue` is strict linear dominance at `ℓ`. The lemma `Singularity.T1DefectStep.exists_point_of_isGLB` turns it into the point form.
* The algebraic maximality of `B = h(k(ψ(G)))`. The monomials `ψ(u)` need not lie in `K^h`, so `Singularity.T2UnionMaximal.isAlgebraicallyMaximalIn_unionBase` does not apply to `ψ`. Its proof applies with two changes. A monomial `ψ(u)` of value `1` has `φ(u) = ψ(u)^n₀` of value `1`, so `u = 1`, and the levels `h(k(ψ(H)))` are algebraically maximal by fact (M1). Each value of `B` is the value of a monomial `ψ(u)`, because `k(ψ(H))` is dense in its henselization (Lemma 4.5.1) and each element of `k(ψ(H))` has the value of a Laurent monomial (Lemma 4.3.5). The rest of the proof is the step "the monomials" (Lemma 5.11.2, part 2) and the passage to the directed union of the levels.

## What is not proved

* `DominanceAtValue`, `CaseOneDichotomy` and `CaseTwoOffValue` are Theorem 5.3.8 of the handbook, split as in the merged work on Target T1. The tie theorem 5.3.7 is used in Case 1, so it is a part of `CaseOneDichotomy` and of `DominanceAtValue`. The merged results `Singularity.TieOddDistance` over the union base (`Singularity/Valuation/T2TieOddDistance.lean`) and `Singularity.TieOddPartObstruction` (`Singularity/Valuation/T2TieObstruction.lean`) are inputs of Theorem 5.3.7. They are stated for the union base of a map `φ` with `IsMonomialMap`, after the tame base change of Step 0. This file does not plug them in, because the base here is the union base of `ψ`, and Step 0 (the base change to `G_λ`) is not formalized. For Target T1, `Singularity/Valuation/T1DominanceOffCases.lean` reduces `CaseTwoOffValue` to Sub-case 2b with the graded `p`-basis of the monomials `z^a`, and `Singularity.T1SubCaseTwoB.caseTwoOffValue_holds` proves it. These proofs use the monomials `z^a` of `k(z)` with `a ∈ ℤ^r`, so they do not apply to the union base. The same steps over the union base need a graded `p`-basis of `B`, and this file does not do them.
* Target T2 is not proved here. Local uniformization in characteristic `p` in dimension 4 or more is open, and this file does not prove it.

## References

* The handbook, Volume 9, Proposition 5.4.9, Lemma 5.4.1, Theorems 5.3.7 and 5.3.8, Theorem 5.11.3, Lemma 4.2.30, and Proposition 4.5.12 with Theorem 4.4.4 (the model for Target T1).
-/

namespace Singularity.T2DefectStep

open Polynomial IntermediateField T1DescentAssembly T2Assembly

universe u

section Coordinate

variable {k Ω : Type*} [Field k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω]
  {W : ValuationSubring Ω} {B L : IntermediateField k Ω} {θ₀ θ : Ω} {p : ℕ}

/-- The field `L = B(θ₀)^h` of a coordinate is henselian. -/
theorem isHenselianIn_of_isCoordinateOver (hC : IsCoordinateOver W B L θ₀) :
    IsHenselianIn W.valuation L := by
  rw [← hC.henselization_eq]
  exact (isHenselizationIn_henselization W.valuation _).isHenselianIn

omit [IsAlgClosed Ω] in
/-- **The values.** Let `θ₀` be a coordinate of `L` over `B` and let `L(θ)/L` be a defect step. Then each value of `L(θ)` is a value of `B`. -/
theorem value_of_isDefectStep (hC : IsCoordinateOver W B L θ₀) (hD : IsDefectStep p k W L θ) :
    ∀ u ∈ L ⊔ adjoin k {θ}, u ≠ 0 → ∃ b ∈ B, W.valuation u = W.valuation b := by
  intro u hu hu0
  obtain ⟨b₁, hb₁, h₁⟩ := hD.value u hu hu0
  have hb₁0 : b₁ ≠ 0 := by
    rintro rfl
    rw [map_zero, Valuation.zero_iff] at h₁
    exact hu0 h₁
  obtain ⟨b, hb, h⟩ := hC.value b₁ hb₁ hb₁0
  exact ⟨b, hb, h₁.trans h⟩

omit [IsAlgClosed Ω] in
/-- **The residues.** Let `θ₀` be a coordinate of `L` over `B` and let `L(θ)/L` be a defect step. Then each residue of `L(θ)` is a residue of `B`. -/
theorem residue_of_isDefectStep (hC : IsCoordinateOver W B L θ₀) (hD : IsDefectStep p k W L θ) :
    ∀ u ∈ L ⊔ adjoin k {θ}, W.valuation u = 1 → ∃ b ∈ B, W.valuation (u - b) < 1 := by
  intro u hu hu1
  obtain ⟨b₁, hb₁, h₁⟩ := hD.residue u hu hu1
  have hb₁1 : W.valuation b₁ = 1 := by
    rw [← hu1]
    refine Valuation.map_eq_of_sub_lt _ ?_
    rwa [Valuation.map_sub_swap, hu1]
  obtain ⟨b, hb, h⟩ := hC.residue b₁ hb₁ hb₁1
  refine ⟨b, hb, ?_⟩
  have he : u - b = (u - b₁) + (b₁ - b) := by ring
  rw [he]
  exact Valuation.map_add_lt _ h₁ h

/-- **The henselization** (Volume 9, Proposition 5.4.9, step (g) of the proof). Let `θ₀` be a coordinate of `L` over `B`, let `L(θ)/L` be a defect step, let `c ∈ L`, and let `f ∈ B[X]` with `f(θ₀) = ℘(θ - c)` and the dominance in point form. Then `L(θ)` is the henselization of `B(θ - c)`. -/
theorem henselization_eq_sup_of_dominant (hC : IsCoordinateOver W B L θ₀)
    (hD : IsDefectStep p k W L θ) (hp : 2 ≤ p) {c : Ω} (hc : c ∈ L) {f : B[X]}
    (hf : aeval θ₀ f = (θ - c) ^ p - (θ - c)) (hB : aeval θ₀ (hasseDeriv 1 f) ≠ 0) {a : B}
    (hdom : ∀ j ∈ Finset.Icc 2 f.natDegree,
      W.valuation (aeval θ₀ (hasseDeriv j f)) * W.valuation (θ₀ - a) ^ (j - 1) <
        W.valuation (aeval θ₀ (hasseDeriv 1 f))) :
    henselization W.valuation (B ⊔ adjoin k {θ - c}) = L ⊔ adjoin k {θ} := by
  have hL := isHenselianIn_of_isCoordinateOver hC
  have hBL : B ≤ L := T2Perturbation.IsCoordinateOver.base_le hC
  have hθF : θ ∈ L ⊔ adjoin k {θ} :=
    (le_sup_right : adjoin k {θ} ≤ L ⊔ adjoin k {θ}) (mem_adjoin_simple_self k θ)
  rw [henselization_eq_iff]
  refine ⟨?_, ?_, ?_⟩
  · refine sup_le (hBL.trans le_sup_left) (adjoin_simple_le_iff.2 ?_)
    exact sub_mem hθF ((le_sup_left : L ≤ L ⊔ adjoin k {θ}) hc)
  · refine isHenselianIn_sup_adjoin W.valuation hL ?_
    refine isAlgebraic_of_aeval_eq_mem (X ^ p - X : k[X]) ?_ hD.artinSchreier (by simp)
    rw [natDegree_X_pow_sub_X hp]
    omega
  · intro E hE hFE
    have hθ'E : θ - c ∈ E :=
      hFE ((le_sup_right : adjoin k {θ - c} ≤ B ⊔ adjoin k {θ - c})
        (mem_adjoin_simple_self k _))
    have hBE : B ≤ E := le_sup_left.trans hFE
    have hE' : IsHenselianIn W.valuation (extendScalars hBE) := hE
    have hθ₀E : θ₀ ∈ E := by
      refine mem_of_isHenselianIn_of_dominantIndex_one W.valuation f hB hdom (le_of_eq rfl) hE' ?_
      change aeval θ₀ f ∈ E
      rw [hf]
      exact sub_mem (pow_mem hθ'E p) hθ'E
    have hLE : L ≤ E := by
      rw [← hC.henselization_eq]
      exact (isHenselizationIn_henselization W.valuation _).le_of_isHenselianIn E hE
        (sup_le hBE (adjoin_simple_le_iff.2 hθ₀E))
    refine sup_le hLE (adjoin_simple_le_iff.2 ?_)
    have h := add_mem hθ'E (hLE hc)
    rwa [sub_add_cancel] at h

omit [IsAlgClosed Ω] in
/-- **The transcendence** (Volume 9, Proposition 5.4.9, step (g) of the proof). Let `θ₀` be a coordinate of `L` over `B`. If `θ₀` lies in the henselization of `B(θ')`, then `θ'` is transcendental over `B`. The henselization is separable algebraic over `B(θ')`. So if `θ'` were algebraic over `B`, then `θ₀` would be algebraic over `B`. -/
theorem transcendental_of_mem_henselization (hC : IsCoordinateOver W B L θ₀) {θ' : Ω}
    (hθ₀ : θ₀ ∈ henselization W.valuation (B ⊔ adjoin k {θ'})) : Transcendental B θ' := by
  intro halg
  apply hC.transcendental
  set F := B ⊔ adjoin k {θ'} with hF
  set A := algebraicClosure B Ω with hA
  have hle : ∀ x ∈ F, x ∈ A := by
    have h : F ≤ A.restrictScalars k := by
      refine sup_le (fun x hx => ?_) (adjoin_simple_le_iff.2 ?_)
      · exact mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨x, hx⟩ : B))
      · exact mem_algebraicClosure_iff.2 halg
    exact fun x hx => h hx
  have hsep : IsAlgebraic F θ₀ :=
    (mem_separableClosure_iff.1
      (henselizationOver_le_separableClosure (F := F) W.valuation.valuationSubring
        hθ₀)).isIntegral.isAlgebraic
  let φ : F →+* A :=
    { toFun := fun x => ⟨x, hle x x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let : Algebra F A := φ.toAlgebra
  have : IsScalarTower F A Ω := .of_algebraMap_eq fun _ => rfl
  have hφ : Function.Injective (algebraMap F A) := fun x y h =>
    Subtype.ext (congrArg (fun a : A => (a : Ω)) h)
  have hA' : IsAlgebraic A θ₀ := hsep.extendScalars hφ
  have hmem : θ₀ ∈ algebraicClosure A Ω := mem_algebraicClosure_iff.2 hA'
  rw [algebraicClosure.algebraicClosure_eq_bot, mem_bot] at hmem
  obtain ⟨x, rfl⟩ := hmem
  exact mem_algebraicClosure_iff.1 x.2

/-- **One defect step from a dominant representative** (Volume 9, Proposition 5.4.9, the second part, over each base `B`). Let `θ₀` be a coordinate of `L` over `B`, and let `L(θ)/L` be a defect step. Let `c ∈ L` and `f ∈ B[X]` with `f(θ₀) = ℘(θ - c)`, `f_1(θ₀) ≠ 0`, and `w(f_j(θ₀)) w(θ₀ - a)^(j - 1) < w(f_1(θ₀))` for `2 ≤ j ≤ deg f` and some `a ∈ B`. Then `θ - c` is a coordinate of `L(θ)` over `B`. -/
theorem isCoordinateOver_sup_of_dominant [CharP k p] (hC : IsCoordinateOver W B L θ₀)
    (hD : IsDefectStep p k W L θ) {c : Ω} (hc : c ∈ L) {f : B[X]}
    (hf : aeval θ₀ f = (θ - c) ^ p - (θ - c)) (hB : aeval θ₀ (hasseDeriv 1 f) ≠ 0) {a : B}
    (hdom : ∀ j ∈ Finset.Icc 2 f.natDegree,
      W.valuation (aeval θ₀ (hasseDeriv j f)) * W.valuation (θ₀ - a) ^ (j - 1) <
        W.valuation (aeval θ₀ (hasseDeriv 1 f))) :
    IsCoordinateOver W B (L ⊔ adjoin k {θ}) (θ - c) := by
  have hp := T1DefectStep.prime_of_isDefectStep hD
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  have : Fact p.Prime := ⟨hp⟩
  have hH := henselization_eq_sup_of_dominant hC hD hp.two_le hc hf hB hdom
  have hAS : (θ - c) ^ p - (θ - c) ∈ L := by
    have h := sub_mem hD.artinSchreier (sub_mem (pow_mem hc p) hc)
    rw [sub_pow_char]
    convert h using 1
    ring
  have hnot : θ - c ∉ L := fun h => hD.not_mem (by simpa using add_mem h hc)
  refine ⟨?_, hH, value_of_isDefectStep hC hD, residue_of_isDefectStep hC hD, ?_⟩
  · refine transcendental_of_mem_henselization hC ?_
    rw [hH]
    exact (le_sup_left : L ≤ L ⊔ adjoin k {θ}) hC.mem
  · refine ⟨1, one_ne_zero, fun b hb => ?_⟩
    rw [map_one]
    exact T1DefectStep.one_le_valuation_sub hp (isHenselianIn_of_isCoordinateOver hC) hAS hnot b
      (T2Perturbation.IsCoordinateOver.base_le hC hb)

end Coordinate

section Core

variable {k Ω : Type*} [Field k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω]
  {W : ValuationSubring Ω} {B L : IntermediateField k Ω} {θ₀ θ : Ω} {p : ℕ}

/-- The value of a polynomial over the base `B` at a coordinate `θ₀` of `L` lies in `L`. -/
theorem aeval_mem_of_isCoordinateOver (hC : IsCoordinateOver W B L θ₀) (q : B[X]) :
    aeval θ₀ q ∈ L := by
  rw [aeval_eq_sum_range]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  exact mul_mem (T2Perturbation.IsCoordinateOver.base_le hC (q.coeff i).2) (pow_mem hC.mem i)

/-- **Lemma 4.2.30 (2) from algebraic maximality**, over each base `B`. Let `B` be algebraically maximal in `Ω`, let `θ₀` be a coordinate of `L` over `B`, and let `L(θ)/L` be a defect step. Then `w(℘(θ - c) - b) ≥ 1` for each `c ∈ L` and `b ∈ B`. In additive notation, the distance of `℘(θ - c)` to `B` is at most `0`.

The proof. Assume `w(℘(θ - c) - b) < 1`. The field `L` is henselian, so `℘(θ - c) - b = ℘(y)` for some `y ∈ L`. Put `η = θ - c - y`. Then `℘(η) = b`, so `η` is algebraic over `B`. The field `B(η)` lies in `L(θ)`, so each of its values and residues is one of `B`. Algebraic maximality gives `η ∈ B ⊆ L`, so `θ = η + c + y ∈ L`. This is false. -/
theorem one_le_valuation_sub_of_isAlgebraicallyMaximalIn [CharP k p]
    (hM : IsAlgebraicallyMaximalIn B W.valuation) (hC : IsCoordinateOver W B L θ₀)
    (hD : IsDefectStep p k W L θ) {c : Ω} (hc : c ∈ L) (b : B) :
    1 ≤ W.valuation ((θ - c) ^ p - (θ - c) - algebraMap _ Ω b) := by
  have hp := T1DefectStep.prime_of_isDefectStep hD
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  have : Fact p.Prime := ⟨hp⟩
  have hBL : B ≤ L := T2Perturbation.IsCoordinateOver.base_le hC
  have hbL : (b : Ω) ∈ L := hBL b.2
  obtain ⟨u, hu⟩ : ∃ u : Ω, u = (θ - c) ^ p - (θ - c) := ⟨_, rfl⟩
  rw [← hu]
  have huL : u ∈ L := by
    have h := sub_mem hD.artinSchreier (sub_mem (pow_mem hc p) hc)
    rw [hu, sub_pow_char]
    convert h using 1
    ring
  by_contra hlt
  push Not at hlt
  -- The Hensel step in `L`.
  have : CharP L p := charP_of_injective_algebraMap (algebraMap k L).injective p
  have : HenselianLocalRing (W.valuation.comap (algebraMap L Ω)).valuationSubring :=
    isHenselianIn_of_isCoordinateOver hC
  obtain ⟨y, hy⟩ := exists_pow_sub_self_eq_of_valuation_lt_one
    (W.valuation.comap (algebraMap L Ω)) (p := p) (E := ⟨u - b, sub_mem huL hbL⟩) hlt
  have hyΩ : (y : Ω) ^ p - y = u - b := congrArg Subtype.val hy
  -- The element `η = θ - c - y` has `℘(η) = b`.
  set η := θ - c - (y : Ω) with hη
  have hηp : η ^ p - η = b := by
    have h : (θ - c - (y : Ω)) ^ p = (θ - c) ^ p - (y : Ω) ^ p := sub_pow_char (θ - c) (y : Ω)
    rw [hη]
    linear_combination h - hu - hyΩ
  -- The field `L(θ)` contains `B` and `η`.
  have hθF : θ ∈ L ⊔ adjoin k {θ} :=
    (le_sup_right : adjoin k {θ} ≤ L ⊔ adjoin k {θ}) (mem_adjoin_simple_self k θ)
  have hLF : L ≤ L ⊔ adjoin k {θ} := le_sup_left
  have hBF := hBL.trans hLF
  have hηF : η ∈ extendScalars hBF :=
    sub_mem (sub_mem hθF (hLF hc)) (hLF y.2)
  set E : IntermediateField B Ω := IntermediateField.adjoin _ {η} with hE
  have hEF : E ≤ extendScalars hBF := adjoin_simple_le_iff.2 hηF
  -- The field `E = B(η)` is algebraic over `B`.
  have hint : IsIntegral B η := by
    refine (isAlgebraic_of_aeval_eq_mem (X ^ p - X : k[X]) ?_ b.2 ?_).isIntegral
    · rw [natDegree_X_pow_sub_X hp.two_le]
      exact hp.pos
    · simpa using hηp
  have halg : Algebra.IsAlgebraic B E := by
    have := adjoin.finiteDimensional hint
    exact Algebra.IsAlgebraic.of_finite _ _
  -- The field `E` is immediate over `B`.
  have himm : IsImmediateIn W.valuation E := by
    refine ⟨fun x hx hx0 => ?_, fun x hx hx1 => ?_⟩
    · obtain ⟨b', hb', h⟩ := value_of_isDefectStep hC hD x (hEF hx) hx0
      exact ⟨⟨b', hb'⟩, h⟩
    · obtain ⟨b', hb', h⟩ := residue_of_isDefectStep hC hD x (hEF hx) hx1
      exact ⟨⟨b', hb'⟩, h⟩
  have hbot := hM E halg himm
  have hηE : η ∈ E := mem_adjoin_simple_self _ η
  rw [hbot, mem_bot] at hηE
  obtain ⟨b', hb'⟩ := hηE
  have hηL : η ∈ L := by
    rw [← hb']
    exact hBL b'.2
  refine hD.not_mem ?_
  have h := add_mem (add_mem hηL y.2) hc
  convert h using 1
  rw [hη]
  ring

/-- **No representative of distance at least `0` off the values**, over each base `B`. Let `B` be algebraically maximal in `Ω`, let `θ₀` be a coordinate of `L` over `B`, let `L(θ)/L` be a defect step, and let no `y₀ ∈ B` have as its value the greatest lower bound of the values `w(θ₀ - b)`. Assume the conclusion of Case 2 of Theorem 5.3.8 for this instance (`htwo`). Let `f ∈ B[X]` with `f(θ₀) = ℘(θ - c)`, and assume that for each `x > 1` some `a ∈ B` has `w(f_j(θ₀)) w(θ₀ - a)^j < x` for `1 ≤ j ≤ deg f`. Then we have a contradiction. -/
theorem false_of_forall_lt [CharP k p] (hM : IsAlgebraicallyMaximalIn B W.valuation)
    (hC : IsCoordinateOver W B L θ₀) (hD : IsDefectStep p k W L θ)
    (hoff : ∀ y₀ ∈ B, y₀ ≠ 0 →
      ¬ IsGLB (Set.range fun b : B => W.valuation (θ₀ - algebraMap _ Ω b)) (W.valuation y₀))
    (htwo : ∀ ϖ : Ω, ϖ ≠ 0 →
      IsGLB (Set.range fun b : B => W.valuation (θ₀ - algebraMap _ Ω b)) (W.valuation ϖ) →
      ∀ c ∈ L, ∀ f : B[X], aeval θ₀ f = (θ - c) ^ p - (θ - c) →
        (∀ j ∈ Finset.Icc 1 f.natDegree,
          W.valuation (aeval θ₀ (hasseDeriv j f)) * W.valuation ϖ ^ j ≤ 1) →
        W.valuation (aeval θ₀ (hasseDeriv 1 f)) * W.valuation ϖ < 1 →
        (∃ j ∈ Finset.Icc 2 f.natDegree,
          W.valuation (aeval θ₀ (hasseDeriv j f)) * W.valuation ϖ ^ j = 1) → False)
    {c : Ω} (hc : c ∈ L) {f : B[X]} (hf : aeval θ₀ f = (θ - c) ^ p - (θ - c))
    (hnn : ∀ x : W.ValueGroup, 1 < x → ∃ a : B, ∀ j ∈ Finset.Icc 1 f.natDegree,
      W.valuation (aeval θ₀ (hasseDeriv j f)) * W.valuation (θ₀ - algebraMap _ Ω a) ^ j < x) :
    False := by
  have hnear : ∀ j ∈ Finset.Icc 1 f.natDegree, ∀ x, 1 < x → ∃ a : B,
      W.valuation (aeval θ₀ (hasseDeriv j f)) * W.valuation (θ₀ - algebraMap _ Ω a) ^ j < x :=
    fun j hj x hx => (hnn x hx).imp fun a ha => ha j hj
  -- A dangerous index gives the greatest lower bound.
  have hglb : ∀ j ∈ Finset.Icc 1 f.natDegree,
      (∀ a : B,
        1 ≤ W.valuation (aeval θ₀ (hasseDeriv j f)) * W.valuation (θ₀ - algebraMap _ Ω a) ^ j) →
      ∃ ϖ : Ω, ϖ ≠ 0 ∧ ϖ ^ j * aeval θ₀ (hasseDeriv j f) = 1 ∧
        IsGLB (Set.range fun a : B => W.valuation (θ₀ - algebraMap _ Ω a)) (W.valuation ϖ) := by
    intro j hj hge
    have hj0 : j ≠ 0 := by
      have := (Finset.mem_Icc.1 hj).1
      omega
    have hfj : aeval θ₀ (hasseDeriv j f) ≠ 0 := by
      intro h0
      have h := hge 0
      rw [h0, map_zero, zero_mul] at h
      exact not_le.2 zero_lt_one h
    obtain ⟨ϖ, hϖ⟩ :=
      IsAlgClosed.exists_pow_nat_eq (aeval θ₀ (hasseDeriv j f))⁻¹ (Nat.pos_of_ne_zero hj0)
    have hϖ1 : ϖ ^ j * aeval θ₀ (hasseDeriv j f) = 1 := by rw [hϖ, inv_mul_cancel₀ hfj]
    have hϖ0 : ϖ ≠ 0 := by
      rintro rfl
      rw [zero_pow hj0, zero_mul] at hϖ1
      exact zero_ne_one hϖ1
    refine ⟨ϖ, hϖ0, hϖ1,
      T1DominanceOffValue.isGLB_of_forall_one_le W.valuation hj0 ?_ hge (hnear j hj)⟩
    rw [← map_pow, ← map_mul, hϖ1, map_one]
  -- The index `1` is not dangerous, because `L/B` is immediate.
  have hone : 1 ≤ f.natDegree → ∃ a : B,
      W.valuation (aeval θ₀ (hasseDeriv 1 f)) * W.valuation (θ₀ - algebraMap _ Ω a) ^ 1 < 1 := by
    intro h1
    by_contra hcon
    push Not at hcon
    obtain ⟨ϖ, hϖ0, hϖ1, hG⟩ := hglb 1 (Finset.mem_Icc.2 ⟨le_rfl, h1⟩) hcon
    rw [pow_one] at hϖ1
    have hϖL : ϖ ∈ L := by
      rw [eq_inv_of_mul_eq_one_left hϖ1]
      exact inv_mem (aeval_mem_of_isCoordinateOver hC _)
    obtain ⟨b, hb, hwb⟩ := hC.value ϖ hϖL hϖ0
    have hb0 : b ≠ 0 := by
      rintro rfl
      rw [map_zero, Valuation.zero_iff] at hwb
      exact hϖ0 hwb
    rw [hwb] at hG
    exact hoff b hb hb0 hG
  by_cases hall : ∀ j ∈ Finset.Icc 1 f.natDegree, ∃ a : B,
      W.valuation (aeval θ₀ (hasseDeriv j f)) * W.valuation (θ₀ - algebraMap _ Ω a) ^ j < 1
  · -- All weights are smaller than `1` at one point. This contradicts Lemma 4.2.30 (2).
    obtain ⟨a, ha⟩ := T1DominanceOffValue.exists_forall_lt_one W.valuation f hall
    have h1 := T1DominanceOffValue.valuation_aeval_sub_lt_one W.valuation f ha
    rw [hf] at h1
    exact not_le.2 h1 (one_le_valuation_sub_of_isAlgebraicallyMaximalIn hM hC hD hc _)
  · -- A dangerous index `j ≥ 2`. This is Case 2.
    push Not at hall
    obtain ⟨j, hj, hge⟩ := hall
    obtain ⟨ϖ, hϖ0, hϖ1, hG⟩ := hglb j hj hge
    have hjD := Finset.mem_Icc.1 hj
    have hj2 : 2 ≤ j := by
      by_contra h
      obtain rfl : j = 1 := by omega
      obtain ⟨a, ha⟩ := hone hjD.2
      exact not_le.2 ha (hge a)
    refine htwo ϖ hϖ0 hG c hc f hf
      (fun i hi => T1DominanceOffValue.mul_pow_le_one_of_isGLB W.valuation hG (hnear i hi)) ?_
      ⟨j, Finset.mem_Icc.2 ⟨hj2, hjD.2⟩, ?_⟩
    · obtain ⟨a, ha⟩ := hone (by have := hjD.2; omega)
      rw [pow_one] at ha
      exact (mul_le_mul' le_rfl (hG.1 ⟨a, rfl⟩)).trans_lt ha
    · rw [← map_pow, ← map_mul, mul_comm, hϖ1, map_one]

/-- **The conclusion from the dichotomy of Case 1**, over each base `B`. Under the hypotheses of `false_of_forall_lt`, a representative with the dominance in point form or with a distance at least `0` gives a representative with the dominance in point form. -/
theorem exists_dominant_of_caseOne [CharP k p] (hM : IsAlgebraicallyMaximalIn B W.valuation)
    (hC : IsCoordinateOver W B L θ₀) (hD : IsDefectStep p k W L θ)
    (hoff : ∀ y₀ ∈ B, y₀ ≠ 0 →
      ¬ IsGLB (Set.range fun b : B => W.valuation (θ₀ - algebraMap _ Ω b)) (W.valuation y₀))
    (htwo : ∀ ϖ : Ω, ϖ ≠ 0 →
      IsGLB (Set.range fun b : B => W.valuation (θ₀ - algebraMap _ Ω b)) (W.valuation ϖ) →
      ∀ c ∈ L, ∀ f : B[X], aeval θ₀ f = (θ - c) ^ p - (θ - c) →
        (∀ j ∈ Finset.Icc 1 f.natDegree,
          W.valuation (aeval θ₀ (hasseDeriv j f)) * W.valuation ϖ ^ j ≤ 1) →
        W.valuation (aeval θ₀ (hasseDeriv 1 f)) * W.valuation ϖ < 1 →
        (∃ j ∈ Finset.Icc 2 f.natDegree,
          W.valuation (aeval θ₀ (hasseDeriv j f)) * W.valuation ϖ ^ j = 1) → False)
    (hone : ∃ c ∈ L, ∃ f : B[X], aeval θ₀ f = (θ - c) ^ p - (θ - c) ∧
      ((aeval θ₀ (hasseDeriv 1 f) ≠ 0 ∧ ∃ a : B, ∀ j ∈ Finset.Icc 2 f.natDegree,
          W.valuation (aeval θ₀ (hasseDeriv j f)) * W.valuation (θ₀ - a) ^ (j - 1) <
            W.valuation (aeval θ₀ (hasseDeriv 1 f))) ∨
        ∀ x : W.ValueGroup, 1 < x → ∃ a : B, ∀ j ∈ Finset.Icc 1 f.natDegree,
          W.valuation (aeval θ₀ (hasseDeriv j f)) *
            W.valuation (θ₀ - algebraMap _ Ω a) ^ j < x)) :
    ∃ c ∈ L, ∃ f : B[X], aeval θ₀ f = (θ - c) ^ p - (θ - c) ∧
      aeval θ₀ (hasseDeriv 1 f) ≠ 0 ∧ ∃ a : B, ∀ j ∈ Finset.Icc 2 f.natDegree,
        W.valuation (aeval θ₀ (hasseDeriv j f)) * W.valuation (θ₀ - a) ^ (j - 1) <
          W.valuation (aeval θ₀ (hasseDeriv 1 f)) := by
  obtain ⟨c, hc, f, hf, hdom | hnn⟩ := hone
  · exact ⟨c, hc, f, hf, hdom⟩
  · exact (false_of_forall_lt hM hC hD hoff htwo hc hf hnn).elim

/-- **The irrational case**, over each base `B`. Let `B` be algebraically maximal in `Ω`, let `θ₀` be a coordinate of `L` over `B`, and let `L(θ)/L` be a defect step. Assume that the values `w(θ₀ - b)` with `b ∈ B` have no greatest lower bound in the value group of `Ω`. In additive notation, the distance `λ` is not in `QG'`. Then the dichotomy of Case 1 alone gives a representative with the dominance in point form. Case 2 does not occur. -/
theorem exists_dominant_of_not_isGLB [CharP k p] (hM : IsAlgebraicallyMaximalIn B W.valuation)
    (hC : IsCoordinateOver W B L θ₀) (hD : IsDefectStep p k W L θ)
    (hirr : ∀ ℓ : W.ValueGroup,
      ¬ IsGLB (Set.range fun b : B => W.valuation (θ₀ - algebraMap _ Ω b)) ℓ)
    (hone : ∃ c ∈ L, ∃ f : B[X], aeval θ₀ f = (θ - c) ^ p - (θ - c) ∧
      ((aeval θ₀ (hasseDeriv 1 f) ≠ 0 ∧ ∃ a : B, ∀ j ∈ Finset.Icc 2 f.natDegree,
          W.valuation (aeval θ₀ (hasseDeriv j f)) * W.valuation (θ₀ - a) ^ (j - 1) <
            W.valuation (aeval θ₀ (hasseDeriv 1 f))) ∨
        ∀ x : W.ValueGroup, 1 < x → ∃ a : B, ∀ j ∈ Finset.Icc 1 f.natDegree,
          W.valuation (aeval θ₀ (hasseDeriv j f)) *
            W.valuation (θ₀ - algebraMap _ Ω a) ^ j < x)) :
    ∃ c ∈ L, ∃ f : B[X], aeval θ₀ f = (θ - c) ^ p - (θ - c) ∧
      aeval θ₀ (hasseDeriv 1 f) ≠ 0 ∧ ∃ a : B, ∀ j ∈ Finset.Icc 2 f.natDegree,
        W.valuation (aeval θ₀ (hasseDeriv j f)) * W.valuation (θ₀ - a) ^ (j - 1) <
          W.valuation (aeval θ₀ (hasseDeriv 1 f)) :=
  exists_dominant_of_caseOne hM hC hD (fun _ _ _ h => hirr _ h)
    (fun _ _ h => absurd h (hirr _)) hone

end Core

section RootBase

open T2UnionMaximal UnionLevels

variable {p r : ℕ} {k K Ω : Type*} [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K]
  [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω]
  [IsScalarTower k K Ω] {V : ValuationSubring K} [Algebra k V] [IsScalarTower k V K]
  {W : ValuationSubring Ω} {g : Fin r → Additive V.ValueGroupˣ} {x : Fin r → K}
  {φ ψ : V.ValueGroupˣ →* Ωˣ}

omit [IsAlgClosed k] [IsAlgClosed Ω] [Algebra.IsAlgebraic K Ω] [IsScalarTower k V K] in
/-- **A root monomial of value `1` is `1`.** Let `φ` be a monomial map, and let `ψ(u) ^ n₀ = φ(u)` with `n₀ > 0`. If `w(ψ(u)) = 1`, then `w(φ(u)) = 1`, so `u = 1`. -/
theorem eq_one_of_valuation_root_eq_one (hS : IsT2Setting r k K Ω V W)
    (hφ : IsMonomialMap k K V W g x φ) {n₀ : ℕ} (hψ : ∀ u, ψ u ^ n₀ = φ u) {u : V.ValueGroupˣ}
    (hu : W.valuation (ψ u : Ω) = 1) : u = 1 := by
  refine eq_one_of_valuation_eq_one hS hφ ?_
  rw [← hψ u, Units.val_pow_eq_pow_val, map_pow, hu, one_pow]

omit [IsAlgClosed k] [Algebra k K] [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]
  [IsScalarTower k K Ω] [Algebra k V] [IsScalarTower k V K] in
/-- **The monomials of a level** (Volume 9, Lemma 5.11.1, part 3, the proof, for the monomials `ψ`). Let a monomial `ψ(u)` of value `1` have `u = 1`. Let `H` be a finitely generated subgroup of the value group `G` of `V`. Then `k(ψ(H)) = k(y)` for monomials `y_j = ψ(b_j)` with free values, and each Laurent monomial in `y` is a monomial `ψ(u)`. -/
theorem exists_free_of_level (h1 : ∀ u : V.ValueGroupˣ, W.valuation (ψ u : Ω) = 1 → u = 1)
    {H : AddSubgroup (Additive V.ValueGroupˣ)} (hH : H.FG) :
    ∃ (n : ℕ) (y : Fin n → Ω), monomialField k (monomial ψ) H = adjoin k (Set.range y) ∧
      (∀ j, y j ≠ 0) ∧ HasFreeValues W y ∧
        ∀ c : Fin n → ℤ, ∃ u : V.ValueGroupˣ, laurentMonomial y c = (ψ u : Ω) := by
  classical
  have : Module.Finite ℤ H :=
    Module.Finite.iff_addGroup_fg.mpr ((AddGroup.fg_iff_addSubgroup_fg H).mpr hH)
  obtain ⟨n, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := H)
  set y : Fin n → Ω := fun j => monomial ψ (b j : Additive V.ValueGroupˣ) with hy
  have hy0 : ∀ j, y j ≠ 0 := fun j => Units.ne_zero _
  have hsum : ∀ c : Fin n → ℤ,
      monomial ψ (∑ j, c j • (b j : Additive V.ValueGroupˣ)) = laurentMonomial y c := by
    intro c
    simp [T2UnionMaximal.monomial, laurentMonomial, hy, toMul_sum, toMul_zsmul, map_prod, map_zpow]
  refine ⟨n, y, ?_, hy0, ?_, fun c => ⟨_, (hsum c).symm⟩⟩
  · apply le_antisymm
    · rw [monomialField, adjoin_le_iff]
      rintro _ ⟨a, ha, rfl⟩
      have ha' : a = ∑ j, (b.repr ⟨a, ha⟩ j) • (b j : Additive V.ValueGroupˣ) := by
        have h := congrArg Subtype.val (b.sum_repr ⟨a, ha⟩)
        rw [AddSubgroup.val_finsetSum] at h
        simpa using h.symm
      rw [ha', hsum, laurentMonomial]
      exact prod_mem fun j _ => zpow_mem (subset_adjoin k (Set.range y) ⟨j, rfl⟩) _
    · rw [adjoin_le_iff]
      rintro _ ⟨j, rfl⟩
      exact monomial_mem_monomialField _ (b j).2
  · intro c hc
    rw [← hsum] at hc
    have h0 := h1 (Additive.toMul (∑ j, c j • (b j : Additive V.ValueGroupˣ))) hc
    have h0' : ∑ j, c j • b j = 0 := by
      apply Subtype.ext
      rw [AddSubgroup.val_finsetSum]
      have h2 : Additive.toMul (∑ j, c j • (b j : Additive V.ValueGroupˣ)) = Additive.toMul 0 := by
        simpa using h0
      simpa using Additive.toMul.injective h2
    funext j
    exact Fintype.linearIndependent_iff.mp b.linearIndependent c h0' j

/-- **A level of `G'` is algebraically maximal** (Volume 9, Lemma 5.11.1, part 3, of the handbook, for the monomials `ψ`). Let a monomial `ψ(u)` of value `1` have `u = 1`, and let `H` be a finitely generated subgroup of the value group of `V`. Then the level `h(k(ψ(H)))` is algebraically maximal in `Ω`. This is fact (M1) (`Singularity.isAlgebraicallyMaximalIn_henselization_of_hasFreeValues`) for the monomials of `exists_free_of_level`. -/
theorem isAlgebraicallyMaximalIn_level_of_eq_one (hp : p.Prime) (hS : IsT2Setting r k K Ω V W)
    (h1 : ∀ u : V.ValueGroupˣ, W.valuation (ψ u : Ω) = 1 → u = 1)
    {H : AddSubgroup (Additive V.ValueGroupˣ)} (hH : H.FG) :
    IsAlgebraicallyMaximalIn (level k W ψ H) W.valuation := by
  have : Fact p.Prime := ⟨hp⟩
  have hk : ∀ c : k, c ≠ 0 → W.valuation (algebraMap k Ω c) = 1 := fun _ hc =>
    valuation_algebraMap_eq_one_of_isT2Setting hS hc
  obtain ⟨n, y, hfield, hy0, hind, -⟩ := exists_free_of_level (k := k) h1 hH
  have := mulArchimedean_of_isT2Setting hS
  rw [level, hfield]
  exact isAlgebraicallyMaximalIn_henselization_of_hasFreeValues p hk
    (T1DominanceInputs.algebraicIndependent_of_hasFreeValues hk hy0 hind) hind

omit [IsAlgClosed k] in
/-- **Each value of the union base of `G'` is the value of a monomial** (Volume 9, Lemma 5.4.1, part 2, of the handbook). Let a monomial `ψ(u)` of value `1` have `u = 1`. Let `b ≠ 0` lie in `h(k(ψ(G)))`. Then `w(b) = w(ψ(u))` for some `u`. The element `b` lies in a level `h(k(y))`. The field `k(y)` is dense in `h(k(y))` (Lemma 4.5.1), and each nonzero element of `k(y)` has the value of a Laurent monomial in `y` (Lemma 4.3.5). -/
theorem exists_valuation_root_eq (g : Fin r → Additive V.ValueGroupˣ)
    (hS : IsT2Setting r k K Ω V W) (h1 : ∀ u : V.ValueGroupˣ, W.valuation (ψ u : Ω) = 1 → u = 1)
    {b : Ω} (hb : b ∈ unionBase k W ψ) (hb0 : b ≠ 0) :
    ∃ u : V.ValueGroupˣ, W.valuation (ψ u : Ω) = W.valuation b := by
  obtain ⟨H, hbH⟩ := exists_mem_level_of_mem_unionBase g ψ hb
  have hk : ∀ c : k, c ≠ 0 → W.valuation (algebraMap k Ω c) = 1 := fun _ hc =>
    valuation_algebraMap_eq_one_of_isT2Setting hS hc
  obtain ⟨n, y, hfield, hy0, hind, hmon⟩ := exists_free_of_level (k := k) h1 H.2.2.2
  obtain ⟨c, hc, hbc⟩ := T2Assembly.exists_valuation_sub_lt hS
    (monomialField k (monomial ψ) H.1) hbH hb0
  have hcb : W.valuation c = W.valuation b :=
    Valuation.map_eq_of_sub_lt W.valuation (by rwa [Valuation.map_sub_swap])
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, eq_comm, Valuation.zero_iff] at hcb
    exact hb0 hcb
  rw [hfield] at hc
  obtain ⟨m, hm⟩ :=
    T1DominanceInputs.exists_valuation_eq_laurentMonomial_of_mem_adjoin hk hy0 hind hc hc0
  obtain ⟨u, hu⟩ := hmon m
  exact ⟨u, by rw [← hu, ← hm, hcb]⟩

/-- **The step "the monomials" for the union base of `G'`** (Volume 9, Lemma 5.11.2, part 2, of the handbook, with Lemma 3.55.10, part 3, for the monomials `ψ`). Let `L'` be a finite extension of a level `B_H` in `Ω`. Then `Γ_{L'} ∩ Γ_B ⊆ Γ_{L' ∩ B}` for the union base `B` of `G'`. The proof is the proof of `Singularity.T2UnionMaximal.valueGroup_inf_le_level`, with `exists_valuation_root_eq` in place of the density of `K` in `K^h`. -/
theorem valueGroup_inf_le_level_of_eq_one (hp : p.Prime) (hS : IsT2Setting r k K Ω V W)
    (hd : IsMonomialData p V g x)
    (h1 : ∀ u : V.ValueGroupˣ, W.valuation (ψ u : Ω) = 1 → u = 1)
    {H : AddSubgroup (Additive V.ValueGroupˣ)} (hH : IsLevel g ⊤ H) (L' : Subfield Ω)
    (hiL : (level k W ψ H).toSubfield ≤ L') (hfin : (level k W ψ H).toSubfield.relfinrank L' ≠ 0) :
    valueGroup W L' ⊓ valueGroup W (unionBase k W ψ).toSubfield ≤
      valueGroup W (L' ⊓ (unionBase k W ψ).toSubfield) := by
  rintro a ⟨⟨z, hz, hza⟩, ⟨b, hb, hba⟩⟩
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [map_zero] at hba
    exact Units.ne_zero _ hba.symm
  obtain ⟨u, hu⟩ := exists_valuation_root_eq g hS h1 hb hb0
  -- A power of the monomial lies in the level.
  obtain ⟨N, hN, hNu⟩ := (UnionBase.isUnionBasePair_of_valueGroup V hp hS.data.rationalRank_eq
    hd.independent).primeToP (Additive.ofMul u) (AddSubgroup.mem_top _)
  have hpow : (ψ u : Ω) ^ N ∈ L' := by
    have h2 := monomial_mem_level (k := k) (W := W) ψ (hH.1 hNu)
    rw [monomial_nsmul] at h2
    exact hiL h2
  -- The extension `L'` is henselian with residue field `k`.
  set Bi := (level k W ψ H).toSubfield with hBi
  have hfd := (relfinrank_ne_zero_iff hiL).mp hfin
  have : HenselianLocalRing (W.comap (algebraMap Bi Ω)) := henselianLocalRing_level ψ H
  set L'' : IntermediateField Bi Ω := Subfield.extendScalars hiL with hL''
  have : FiniteDimensional Bi L'' := hfd
  have : Algebra.IsAlgebraic Bi L'' := Algebra.IsAlgebraic.of_finite _ _
  have hL : HenselianLocalRing (W.comap (algebraMap L'' Ω)) :=
    henselianLocalRing_of_isAlgebraic (E := Bi) W
  have : HenselianLocalRing (W.comap L'.subtype) := hL
  obtain ⟨e⟩ := nonempty_ringEquiv_residueField_of_level_le (φ := ψ) hS H hiL
  have : IsAlgClosed (IsLocalRing.ResidueField (W.comap L'.subtype)) := by
    refine IsAlgClosed.of_exists_root (k := IsLocalRing.ResidueField (W.comap L'.subtype))
      fun P _ hP => ?_
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_root (P.map e.symm.toRingHom)
      (by rw [degree_map]; exact (degree_pos_of_irreducible hP).ne')
    have h := congrArg e.toRingHom ht.eq_zero
    rw [eval_map, hom_eval₂, map_zero] at h
    rw [show e.toRingHom.comp e.symm.toRingHom = RingHom.id _ by ext; simp, eval₂_id] at h
    exact ⟨_, h⟩
  have : CharP (IsLocalRing.ResidueField (W.comap L'.subtype)) p :=
    charP_of_injective_ringHom (f := e.toRingHom) e.injective p
  have hroot : HasPrimeToPRoots W p L' := hasPrimeToPRoots_of_henselian hp.ne_one L'
  have hu' : (ψ u : Ω) ∈ L' := hroot N hN _ hpow ⟨z, hz, by rw [hu, hba, hza]⟩
  exact ⟨_, ⟨hu', mem_unionBase ψ u⟩, by rw [hu, hba]⟩

/-- **The union base of `G'` is algebraically maximal** (Volume 9, Lemma 5.4.1, part 3, and Theorem 5.11.3, part 1, of the handbook, for the monomials `ψ`). Let `x` be monomial data, and let a monomial `ψ(u)` of value `1` have `u = 1`. Then the union base `h(k(ψ(G)))` is algebraically maximal in `Ω`. The proof is the proof of `Singularity.T2UnionMaximal.isAlgebraicallyMaximalIn_unionBase` (kernel K1) for `ψ`: the passage `Singularity.UnionLevels.isAlgebraicallyMaximalIn_of_directed` over the levels. -/
theorem isAlgebraicallyMaximalIn_unionBase_of_eq_one (hp : p.Prime)
    (hS : IsT2Setting r k K Ω V W) (hd : IsMonomialData p V g x)
    (h1 : ∀ u : V.ValueGroupˣ, W.valuation (ψ u : Ω) = 1 → u = 1) :
    IsAlgebraicallyMaximalIn (unionBase k W ψ) W.valuation := by
  have h := isAlgebraicallyMaximalIn_of_directed (V := W)
    (Bs := fun H : {H // IsLevel g ⊤ H} => (level k W ψ H.1).toSubfield)
    (directed_level_toSubfield g ψ) (B := (unionBase k W ψ).toSubfield)
    (fun H _ hz => level_le_unionBase ψ H.1 hz)
    (fun z hz => exists_mem_level_of_mem_unionBase g ψ hz)
    (fun H L' _ _ => residueOver_level hS H.1 L')
    (fun H L' hiL hfin => valueGroup_inf_le_level_of_eq_one hp hS hd h1 H.2 L' hiL hfin)
    (fun H => isAlgebraicallyMaximalIn_level_of_eq_one hp hS h1 H.2.2.2)
  exact h

end RootBase

section Hypotheses

/-- **The union base of `G'` is algebraically maximal** (Volume 9, Lemma 5.4.1, part 3 of the handbook, from Theorem 5.11.3 for the union base pair `(G', n₀⁻¹Γ)`). Let `p` be a prime, let `φ` be the monomials of Lemma 3.55.11, let `n₀ ≥ 1` be prime to `p`, and let `ψ` have `ψ(u) ^ n₀ = φ(u)` for each `u` in the value group `G` of `V`. Then the union base `h(k(ψ(G)))` of `G' = n₀⁻¹G` is algebraically maximal in `Ω`. For `n₀ = 1` this is `Singularity.T2Perturbation.UnionBaseMaximal` (kernel K1). This statement is proved (`rootBaseMaximal_holds`). -/
def RootBaseMaximal (p r : ℕ) : Prop :=
  ∀ (k K Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K] [Field Ω]
    [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K] (W : ValuationSubring Ω),
    p.Prime → IsT2Setting r k K Ω V W → ∀ (g : Fin r → Additive V.ValueGroupˣ) (x : Fin r → K)
      (φ : V.ValueGroupˣ →* Ωˣ) (n₀ : ℕ) (ψ : V.ValueGroupˣ →* Ωˣ), IsMonomialData p V g x →
      IsMonomialMap k K V W g x φ → 0 < n₀ → n₀.Coprime p → (∀ u, ψ u ^ n₀ = φ u) →
        IsAlgebraicallyMaximalIn (unionBase k W ψ) W.valuation

/-- **The dominant representative** (Volume 9, Proposition 5.4.9, the first part, from Theorem 5.3.8). In the setting of `Singularity.T2Assembly.DefectStep`, there are `c ∈ L` and `f ∈ B[X]` over the union base `B` of `G'` with `f(θ₀) = ℘(θ - c)` and the dominant index `J(f) = 1`, in point form: `f_1(θ₀) ≠ 0`, and there is `a ∈ B` with `w(f_j(θ₀)) w(θ₀ - a)^(j - 1) < w(f_1(θ₀))` for `2 ≤ j ≤ deg f`. This is a step of the reduction. -/
def DominantRepresentative (p r : ℕ) : Prop :=
  ∀ (k K Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K] [Field Ω]
    [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K] (W : ValuationSubring Ω),
    IsT2Setting r k K Ω V W → ∀ (g : Fin r → Additive V.ValueGroupˣ) (x : Fin r → K)
      (φ : V.ValueGroupˣ →* Ωˣ) (n₀ : ℕ) (ψ : V.ValueGroupˣ →* Ωˣ) (L : IntermediateField k Ω)
      (θ₀ θ : Ω), IsMonomialData p V g x → IsMonomialMap k K V W g x φ → 0 < n₀ →
      n₀.Coprime p → (∀ u, ψ u ^ n₀ = φ u) → IsCoordinateOver W (unionBase k W ψ) L θ₀ →
      IsDefectStep p k W L θ →
        ∃ c ∈ L, ∃ f : (unionBase k W ψ)[X], aeval θ₀ f = (θ - c) ^ p - (θ - c) ∧
          aeval θ₀ (hasseDeriv 1 f) ≠ 0 ∧ ∃ a : unionBase k W ψ,
            ∀ j ∈ Finset.Icc 2 f.natDegree,
              W.valuation (aeval θ₀ (hasseDeriv j f)) * W.valuation (θ₀ - a) ^ (j - 1) <
                W.valuation (aeval θ₀ (hasseDeriv 1 f))

/-- **The dominance at a value** (Volume 9, Theorem 5.3.8 of the handbook, for `λ ∈ G'`, with Theorem 5.3.7 in Case 1). In the setting of `Singularity.T2Assembly.DefectStep`, let the greatest lower bound `ℓ` of the values `w(θ₀ - b)` with `b` in the union base `B` of `G'` be the value of some `y₀ ∈ B`. In additive notation, the distance `λ` of `θ₀` to `B` lies in `G'`. Then there are `c ∈ L` and `f ∈ B[X]` with `f(θ₀) = ℘(θ - c)` and strict linear dominance at `ℓ`: `w(f_j(θ₀)) ℓ^j < w(f_1(θ₀)) ℓ` for each `j ≥ 2` (`Singularity.IsLinearlyDominant`). This is `J(f) = 1` at the distance `λ`. -/
def DominanceAtValue (p r : ℕ) : Prop :=
  ∀ (k K Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K] [Field Ω]
    [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K] (W : ValuationSubring Ω),
    IsT2Setting r k K Ω V W → ∀ (g : Fin r → Additive V.ValueGroupˣ) (x : Fin r → K)
      (φ : V.ValueGroupˣ →* Ωˣ) (n₀ : ℕ) (ψ : V.ValueGroupˣ →* Ωˣ) (L : IntermediateField k Ω)
      (θ₀ θ : Ω), IsMonomialData p V g x → IsMonomialMap k K V W g x φ → 0 < n₀ →
      n₀.Coprime p → (∀ u, ψ u ^ n₀ = φ u) → IsCoordinateOver W (unionBase k W ψ) L θ₀ →
      IsDefectStep p k W L θ →
        ∀ y₀ ∈ unionBase k W ψ, y₀ ≠ 0 →
          IsGLB (Set.range fun b : unionBase k W ψ => W.valuation (θ₀ - algebraMap _ Ω b))
            (W.valuation y₀) →
          ∃ c ∈ L, ∃ f : (unionBase k W ψ)[X], aeval θ₀ f = (θ - c) ^ p - (θ - c) ∧
            IsLinearlyDominant W.valuation θ₀ (W.valuation y₀) (f.map (algebraMap _ Ω))

/-- **The dominance off the values** (Volume 9, Theorem 5.3.8, for `λ ∉ G'`). This is `DominantRepresentative` for the instances where no `y₀` in the union base `B` of `G'` has as its value the greatest lower bound of the values `w(θ₀ - b)` with `b ∈ B`. This is a step of the reduction. `dominanceOffValue_of_cases` proves it from `CaseOneDichotomy` and `CaseTwoOffValue`, with `rootBaseMaximal_holds`. -/
def DominanceOffValue (p r : ℕ) : Prop :=
  ∀ (k K Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K] [Field Ω]
    [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K] (W : ValuationSubring Ω),
    IsT2Setting r k K Ω V W → ∀ (g : Fin r → Additive V.ValueGroupˣ) (x : Fin r → K)
      (φ : V.ValueGroupˣ →* Ωˣ) (n₀ : ℕ) (ψ : V.ValueGroupˣ →* Ωˣ) (L : IntermediateField k Ω)
      (θ₀ θ : Ω), IsMonomialData p V g x → IsMonomialMap k K V W g x φ → 0 < n₀ →
      n₀.Coprime p → (∀ u, ψ u ^ n₀ = φ u) → IsCoordinateOver W (unionBase k W ψ) L θ₀ →
      IsDefectStep p k W L θ →
        (∀ y₀ ∈ unionBase k W ψ, y₀ ≠ 0 →
          ¬ IsGLB (Set.range fun b : unionBase k W ψ => W.valuation (θ₀ - algebraMap _ Ω b))
            (W.valuation y₀)) →
        ∃ c ∈ L, ∃ f : (unionBase k W ψ)[X], aeval θ₀ f = (θ - c) ^ p - (θ - c) ∧
          aeval θ₀ (hasseDeriv 1 f) ≠ 0 ∧ ∃ a : unionBase k W ψ,
            ∀ j ∈ Finset.Icc 2 f.natDegree,
              W.valuation (aeval θ₀ (hasseDeriv j f)) * W.valuation (θ₀ - a) ^ (j - 1) <
                W.valuation (aeval θ₀ (hasseDeriv 1 f))

/-- **The dichotomy of Case 1** (Volume 9, Theorem 5.3.8, the proof: the reduction, the components, the parts (a) and (b), the classes, and Case 1 with the tie theorem 5.3.7). In the setting of `Singularity.T2Assembly.DefectStep`, let no `y₀` in the union base `B` of `G'` have as its value the greatest lower bound of the values `w(θ₀ - b)` with `b ∈ B`. Then there are `c ∈ L` and `f ∈ B[X]` with `f(θ₀) = ℘(θ - c)` such that the dominant index `J(f)` is `1` in point form, or the distance of `f` is at least `0` in point form: for each `x > 1` some `a ∈ B` has `w(f_j(θ₀)) w(θ₀ - a)^j < x` for `1 ≤ j ≤ deg f`.

In the handbook, the representative is `f^0`. If `μ' < 0`, Case 1 gives `J(f^0) = 1` with Theorem 5.3.7. If `μ' = 0`, the part (a) gives `λ_{f^0(t)} ≥ 0`, and Lemma 4.2.26 gives `β_j + jλ ≥ 0` for each `j ≥ 1`. -/
def CaseOneDichotomy (p r : ℕ) : Prop :=
  ∀ (k K Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K] [Field Ω]
    [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K] (W : ValuationSubring Ω),
    IsT2Setting r k K Ω V W → ∀ (g : Fin r → Additive V.ValueGroupˣ) (x : Fin r → K)
      (φ : V.ValueGroupˣ →* Ωˣ) (n₀ : ℕ) (ψ : V.ValueGroupˣ →* Ωˣ) (L : IntermediateField k Ω)
      (θ₀ θ : Ω), IsMonomialData p V g x → IsMonomialMap k K V W g x φ → 0 < n₀ →
      n₀.Coprime p → (∀ u, ψ u ^ n₀ = φ u) → IsCoordinateOver W (unionBase k W ψ) L θ₀ →
      IsDefectStep p k W L θ →
        (∀ y₀ ∈ unionBase k W ψ, y₀ ≠ 0 →
          ¬ IsGLB (Set.range fun b : unionBase k W ψ => W.valuation (θ₀ - algebraMap _ Ω b))
            (W.valuation y₀)) →
        ∃ c ∈ L, ∃ f : (unionBase k W ψ)[X], aeval θ₀ f = (θ - c) ^ p - (θ - c) ∧
          ((aeval θ₀ (hasseDeriv 1 f) ≠ 0 ∧ ∃ a : unionBase k W ψ,
              ∀ j ∈ Finset.Icc 2 f.natDegree,
                W.valuation (aeval θ₀ (hasseDeriv j f)) * W.valuation (θ₀ - a) ^ (j - 1) <
                  W.valuation (aeval θ₀ (hasseDeriv 1 f))) ∨
            ∀ x : W.ValueGroup, 1 < x → ∃ a : unionBase k W ψ,
              ∀ j ∈ Finset.Icc 1 f.natDegree,
                W.valuation (aeval θ₀ (hasseDeriv j f)) *
                  W.valuation (θ₀ - algebraMap _ Ω a) ^ j < x)

/-- **Case 2 off the values** (Volume 9, Theorem 5.3.8, the proof, Case 2 with Sub-cases 2a and 2b). In the setting of `Singularity.T2Assembly.DefectStep`, let no `y₀` in the union base `B` of `G'` have as its value the greatest lower bound of the values `w(θ₀ - b)` with `b ∈ B`, and let this bound be `w(ϖ)` with `ϖ ∈ Ω`. Then no `f ∈ B[X]` with `f(θ₀) = ℘(θ - c)` for some `c ∈ L` has `β_j w(ϖ)^j ≤ 1` for each `j ≥ 1`, `β_1 w(ϖ) < 1`, and `β_j w(ϖ)^j = 1` for some `j ≥ 2`.

In the handbook, this `f` is a representative `f_1` with `λ_{f_1(t)} = 0` and `J(f_1) ≥ 2`. Sub-case 2a lowers `J` with `℘(b X^{J/p})` if `β_J ∈ pG'`. Sub-case 2b gives `λ ∉ G'` and a contradiction with the defect if `β_J ∉ pG'`, by Lemma 4.4.3 and Lemma 4.2.31. At the end `J = 1`, and then `λ = -β_1 ∈ G'`, which is false off the values. -/
def CaseTwoOffValue (p r : ℕ) : Prop :=
  ∀ (k K Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K] [Field Ω]
    [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K] (W : ValuationSubring Ω),
    IsT2Setting r k K Ω V W → ∀ (g : Fin r → Additive V.ValueGroupˣ) (x : Fin r → K)
      (φ : V.ValueGroupˣ →* Ωˣ) (n₀ : ℕ) (ψ : V.ValueGroupˣ →* Ωˣ) (L : IntermediateField k Ω)
      (θ₀ θ : Ω), IsMonomialData p V g x → IsMonomialMap k K V W g x φ → 0 < n₀ →
      n₀.Coprime p → (∀ u, ψ u ^ n₀ = φ u) → IsCoordinateOver W (unionBase k W ψ) L θ₀ →
      IsDefectStep p k W L θ →
        (∀ y₀ ∈ unionBase k W ψ, y₀ ≠ 0 →
          ¬ IsGLB (Set.range fun b : unionBase k W ψ => W.valuation (θ₀ - algebraMap _ Ω b))
            (W.valuation y₀)) →
        ∀ ϖ : Ω, ϖ ≠ 0 →
          IsGLB (Set.range fun b : unionBase k W ψ => W.valuation (θ₀ - algebraMap _ Ω b))
            (W.valuation ϖ) →
          ∀ c ∈ L, ∀ f : (unionBase k W ψ)[X], aeval θ₀ f = (θ - c) ^ p - (θ - c) →
            (∀ j ∈ Finset.Icc 1 f.natDegree,
              W.valuation (aeval θ₀ (hasseDeriv j f)) * W.valuation ϖ ^ j ≤ 1) →
            W.valuation (aeval θ₀ (hasseDeriv 1 f)) * W.valuation ϖ < 1 →
            (∃ j ∈ Finset.Icc 2 f.natDegree,
              W.valuation (aeval θ₀ (hasseDeriv j f)) * W.valuation ϖ ^ j = 1) → False

end Hypotheses

section Reduction

variable {p r : ℕ}

/-- **`RootBaseMaximal` holds** (Volume 9, Lemma 5.4.1, part 3, of the handbook). For each `p` and `r`, the union base of `G' = n₀⁻¹G` is algebraically maximal. A monomial `ψ(u)` of value `1` has `u = 1` (`eq_one_of_valuation_root_eq_one`), and `isAlgebraicallyMaximalIn_unionBase_of_eq_one` applies. -/
theorem rootBaseMaximal_holds (p r : ℕ) : RootBaseMaximal.{u} p r := by
  intro k K Ω _ _ _ _ _ _ _ _ _ _ _ V _ _ W hp hS g x φ n₀ ψ hd hφ _ _ hψ
  exact isAlgebraicallyMaximalIn_unionBase_of_eq_one hp hS hd
    fun _ hu => eq_one_of_valuation_root_eq_one hS hφ hψ hu

/-- **Proposition 5.4.9 from the dominant representative.** `DominantRepresentative p r` implies `Singularity.T2Assembly.DefectStep p r`. -/
theorem defectStep_of_dominantRepresentative (h : DominantRepresentative.{u} p r) :
    T2Assembly.DefectStep.{u} p r := by
  intro k K Ω _ _ _ _ _ _ _ _ _ _ _ V _ _ W hS g x φ n₀ ψ L θ₀ θ hd hφ hn₀ hcop hψ hC hD
  obtain ⟨c, hc, f, hf, hB, a, hdom⟩ := h k K Ω V W hS g x φ n₀ ψ L θ₀ θ hd hφ hn₀ hcop hψ hC hD
  exact ⟨c, hc, isCoordinateOver_sup_of_dominant hC hD hc hf hB hdom⟩

/-- **The case split.** `DominanceAtValue p r` and `DominanceOffValue p r` imply `DominantRepresentative p r`. In the first case, `Singularity.T1DefectStep.exists_point_of_isGLB` turns strict linear dominance at the greatest lower bound into the point form. -/
theorem dominantRepresentative_of_dominance (h₁ : DominanceAtValue.{u} p r)
    (h₂ : DominanceOffValue.{u} p r) : DominantRepresentative.{u} p r := by
  intro k K Ω _ _ _ _ _ _ _ _ _ _ _ V _ _ W hS g x φ n₀ ψ L θ₀ θ hd hφ hn₀ hcop hψ hC hD
  by_cases h : ∃ y₀ ∈ unionBase k W ψ, y₀ ≠ 0 ∧
      IsGLB (Set.range fun b : unionBase k W ψ => W.valuation (θ₀ - algebraMap _ Ω b))
        (W.valuation y₀)
  · obtain ⟨y₀, hy₀, hy₀0, hglb⟩ := h
    obtain ⟨c, hc, f, hf, hdom⟩ :=
      h₁ k K Ω V W hS g x φ n₀ ψ L θ₀ θ hd hφ hn₀ hcop hψ hC hD y₀ hy₀ hy₀0 hglb
    obtain ⟨hB, a, ha⟩ :=
      T1DefectStep.exists_point_of_isGLB W.valuation ((Valuation.ne_zero_iff _).2 hy₀0) hglb f
        hdom
    exact ⟨c, hc, f, hf, hB, a, ha⟩
  · push Not at h
    exact h₂ k K Ω V W hS g x φ n₀ ψ L θ₀ θ hd hφ hn₀ hcop hψ hC hD h

/-- **The dominance off the values from the cases of Theorem 5.3.8.** `CaseOneDichotomy p r` and `CaseTwoOffValue p r` imply `DominanceOffValue p r`. The algebraic maximality of the union base is `rootBaseMaximal_holds`. -/
theorem dominanceOffValue_of_cases (h₁ : CaseOneDichotomy.{u} p r)
    (h₂ : CaseTwoOffValue.{u} p r) : DominanceOffValue.{u} p r := by
  intro k K Ω _ _ _ _ _ _ _ _ _ _ _ V _ _ W hS g x φ n₀ ψ L θ₀ θ hd hφ hn₀ hcop hψ hC hD hoff
  exact exists_dominant_of_caseOne
    (rootBaseMaximal_holds p r k K Ω V W (T1DefectStep.prime_of_isDefectStep hD) hS g x φ n₀ ψ
      hd hφ hn₀ hcop hψ) hC hD
    hoff (h₂ k K Ω V W hS g x φ n₀ ψ L θ₀ θ hd hφ hn₀ hcop hψ hC hD hoff)
    (h₁ k K Ω V W hS g x φ n₀ ψ L θ₀ θ hd hφ hn₀ hcop hψ hC hD hoff)

/-- **Proposition 5.4.9 from three named hypotheses** (Volume 9 of the handbook). `DominanceAtValue p r` (Theorem 5.3.8 for `λ ∈ G'`), `CaseOneDichotomy p r` (Theorem 5.3.8, Case 1 with Theorem 5.3.7, for `λ ∉ G'`) and `CaseTwoOffValue p r` (Theorem 5.3.8, Case 2, for `λ ∉ G'`) imply the hypothesis `Singularity.T2Assembly.DefectStep p r` of the assembly of Target T2. The algebraic maximality of the union base of `G'` (Lemma 5.4.1, part 3) is proved here (`rootBaseMaximal_holds`). Target T2 is not proved here. -/
theorem defectStep_of_cases (hAt : DominanceAtValue.{u} p r) (h₁ : CaseOneDichotomy.{u} p r)
    (h₂ : CaseTwoOffValue.{u} p r) : T2Assembly.DefectStep.{u} p r :=
  defectStep_of_dominantRepresentative
    (dominantRepresentative_of_dominance hAt (dominanceOffValue_of_cases h₁ h₂))

end Reduction

end Singularity.T2DefectStep
