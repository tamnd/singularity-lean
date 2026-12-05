/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T0KernelThreeStep
import Singularity.Valuation.T9ApproximationType
import Singularity.Valuation.T1CutTranscendental
import Singularity.Valuation.T3PerturbGenerators
import Singularity.Valuation.T2ChartStep

/-!
# The test valuations of kernel K3: steps with the full group

This file is part of the Lean work on Target T0 (milestone S17, issue #702). It formalizes some results of Volume 9, Section 14.14 of the handbook, "The test valuations of kernel K3". Kernel K3 is open. This file does not prove it, and it does not prove K3.a, K3.b, K3.c or Target T0.

## Setting

Let `K` be a field over `k`, and let `V` be a valuation subring of `K`. The valuations are multiplicative: a smaller value means a nearer element. The pair `(F, ν)` of the handbook is `(K, V)`. The handbook asks that `(F, ν)` is in the class `𝒦₃(k)` of Definition 14.9.1. Each result below states the parts of this condition that it uses: rank one (`ringKrullDim V = 1`), the residue field `k` (`Function.Surjective (algebraMap k (ResidueField V))`, which follows from `residueTrdeg k V = 0` for an algebraically closed `k`), or `IsFunctionField k K`.

## Main results

* Definition 14.14.3. `HasFullValueGroup V E` says that `Γ_E = Γ`. `IsStepWithFullGroup k V E t` is a step with the full group.
* The remark after Definition 14.14.3. `isImmediateWithin_univ_of_hasFullValueGroup`: if the residue field is `k`, then `K/E` is immediate.
* Lemma 14.14.6. `exists_valuation_sub_lt`: the set `ν(t - E)` has no largest element.
* Theorem 14.14.7.
  * `xor_hasTranscendental_isAlgebraic`: exactly one of the two cases holds.
  * `isStepOverSubfield_of_hasTranscendentalApproximationType` and `isOneStepOverDimThree_of_hasTranscendentalApproximationType`: case 1.
  * `hasTranscendentalApproximationType_of_isStepOverSubfield` and `not_isStepOverSubfield_of_isAlgebraic`: case 2, the claim that `(E, t)` is not a witness. A witness has the transcendental type. For a point of the closure this is `hasTranscendentalApproximationType_of_isApproximatedBy`.
  * `not_isAlgebraicallyMaximalIn_henselization`: case 2, the claim that `E^h` has a proper immediate algebraic extension.
* Corollary 14.14.8.
  * `isOneStepOverDimThree_iff`: part 1.
  * `isOneStepOverDimThree_of_isAlgebraicallyMaximalIn` and `hasLocalUniformization_of_isAlgebraicallyMaximalIn`: part 2.
  * `isAlgebraic_and_not_isAlgebraicallyMaximalIn_of_not_isOneStepOverDimThree`: part 3.
* Lemma 14.14.9. `HahnTwist.twist χ` is the automorphism `σ_χ` of the Hahn field. `HahnTwist.addVal_twist` says that it keeps the valuation, and `HahnTwist.twist_eq_self` says that it fixes the series with support in `G₁`.
* Definition 14.14.17 and Proposition 14.14.18, for K3.a and K3.b. `KernelThreeA`, `KernelThreeB` and their halves `KernelThreeAWild`, `KernelThreeANoFull`, `KernelThreeBWild`, `KernelThreeBNoFull`. `kernelThreeA_iff` and `kernelThreeB_iff` prove the equivalences.

## How the statements differ from the handbook

* The approximation types are those of `Singularity.IsAlgebraicApproximationType` and `Singularity.T5Bridge.HasTranscendentalApproximationType` (Definition 3.58.2). The transcendental type is defined as "no largest element and not algebraic". This is the definition of the handbook.
* In Definition 14.14.3, the condition `F ⊆ h(E(t))` is read inside the algebraic closure `AlgebraicClosure K` for some extension `W` of `V`, as in `Singularity.T0KernelThreeStep.IsOneStepOverDimThree`. The structure does not ask that `(K, V)` is in `𝒦₃(k)`. The results ask for the parts that they use.
* Theorem 14.14.7, case 2. The claim on the pseudo Cauchy sequences in `E` (each cofinal pCs is of algebraic type over `E^h` and has no limit in `E^h`) is not formalized. The last claim is formalized in the form `¬ IsAlgebraicallyMaximalIn E^h`: some algebraic immediate intermediate field of `Ω/E^h` is not `E^h`. The proof does not use the theorem of Kaplansky in the form of Theorem 4.2.6. It uses the other direction of Kaplansky's theory, `Singularity.eventually_valuation_eval_eq_of_isAlgebraicallyMaximalIn`, and Lemma 3.58.5, part 2 (`Singularity.T9ApproximationType.hasTranscendentalApproximationType_henselization_iff`).
* Lemma 14.14.9 is stated for a linearly ordered abelian group `G` and an additive character `χ : AddChar G k`. This is the same as a homomorphism `G → k^×`. The extension of `σ_χ` to an automorphism of an algebraic closure `Ω` that keeps `ν̄` uses the conjugacy of extensions [EP, Theorem 3.2.15]. It is not in this file.
* Definition 14.14.17 and Proposition 14.14.18. The statements are for all algebraically closed fields of characteristic `p`, not for one field `k`, in the form of `Singularity.LocalUniformizationNotCompleteCell`. Only K3.a and K3.b are here. K3.c excludes the class `𝒯₅`, and the class `𝒯₅` has no Lean form. The last claim of Proposition 14.14.18 needs Theorem 14.9.9, and Theorem 14.9.9 is not in Lean.

## What is not formalized

* Remark 14.14.1, Lemma 14.14.2, Proposition 14.14.4, Corollary 14.14.5, Lemma 14.14.10, Proposition 14.14.11, Corollary 14.14.12, Theorem 14.14.13, Definition 14.14.14, Proposition 14.14.19 and the examples. They need the henselization of a subfield of a Hahn field, the series `y_ℓ` and the counting of conjugates.

## References

* The handbook, Volume 9, Section 14.14 (Definition 14.14.3, Lemma 14.14.6, Theorem 14.14.7, Corollary 14.14.8, Lemma 14.14.9, Definition 14.14.17 and Proposition 14.14.18), Section 14.9 (Definitions 14.9.1, 14.9.3 and 14.9.8, Lemma 14.9.4) and Section 3.58 (Definition 3.58.2, Lemmas 3.58.4 and 3.58.5).
-/

open Polynomial

namespace Singularity

namespace T0TestValuations

open T0KernelThreeStep

universe u

/-! ### The residue field -/

section Residue

/-- **The residue field is `k`** (Volume 9, Definition 14.9.1, part 3, of the handbook). Let `k` be algebraically closed, and let the residue field of `V` be algebraic over `k` (`residueTrdeg k V = 0`). Then the map from `k` to the residue field is surjective. -/
theorem algebraMap_residueField_surjective {k K : Type*} [Field k] [IsAlgClosed k] [Field K]
    {V : ValuationSubring K} [Algebra k V] (h0 : residueTrdeg k V = 0) :
    Function.Surjective (algebraMap k (IsLocalRing.ResidueField V)) := by
  have : Algebra.IsAlgebraic k (IsLocalRing.ResidueField V) :=
    (residueTrdeg_eq_zero_iff (k := k) V).1 h0
  exact (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k)).2

end Residue

/-! ### Definition 14.14.3 and Lemma 14.14.6 -/

section Step

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {V : ValuationSubring K}

/-- **The full value group** (Volume 9, Definition 14.14.3 of the handbook, the condition `Γ_E = Γ`). Each nonzero `z ∈ K` has the value of an element of `E`. The other inclusion `Γ_E ⊆ Γ` holds because `E ⊆ K`. -/
def HasFullValueGroup (V : ValuationSubring K) (E : IntermediateField k K) : Prop :=
  ∀ z : K, z ≠ 0 → ∃ c ∈ E, V.valuation z = V.valuation c

variable (k) in
/-- **A step with the full group** (Volume 9, Definition 14.14.3 of the handbook). The pair `(E, t)` has `trdeg_k E = 3`, the element `t ∈ K` is transcendental over `E`, `K` lies in the henselization of `E(t) = k(E ∪ {t})` for some extension `W` of `V` to the algebraic closure of `K`, and `Γ_E = Γ`.

The henselization is read as in `Singularity.T0KernelThreeStep.IsOneStepOverDimThree`. The handbook also asks that `(K, V)` is in the class `𝒦₃(k)`. The structure does not ask this; the results below ask for the parts that they use. -/
structure IsStepWithFullGroup (V : ValuationSubring K) (E : IntermediateField k K) (t : K) :
    Prop where
  /-- The field `E` has transcendence degree 3 over `k`. -/
  trdeg : Algebra.trdeg k E = 3
  /-- The element `t` is transcendental over `E`. -/
  transcendental : Transcendental E t
  /-- The field `K` lies in the henselization of `E(t)`. -/
  le_henselization : ∃ W : ValuationSubring (AlgebraicClosure K),
    W.comap (algebraMap K (AlgebraicClosure K)) = V ∧
      (IsScalarTower.toAlgHom k K (AlgebraicClosure K)).fieldRange ≤ henselization W.valuation
        ((IntermediateField.adjoin k (insert t (E : Set K))).map
          (IsScalarTower.toAlgHom k K (AlgebraicClosure K)))
  /-- The value group of `E` is the value group of `K`. -/
  fullValueGroup : HasFullValueGroup V E

/-- An immediate extension has the full value group. -/
theorem hasFullValueGroup_of_isImmediateWithin {E : IntermediateField k K}
    (h : IsImmediateWithin V (E : Set K) Set.univ) : HasFullValueGroup V E := by
  intro z hz
  obtain ⟨a, ha, hlt⟩ := h z trivial hz
  refine ⟨a, ha, (Valuation.map_eq_of_sub_lt V.valuation ?_).symm⟩
  rwa [Valuation.map_sub_swap]

/-- **The extension is immediate** (Volume 9, the remark after Definition 14.14.3 of the handbook). Let the residue field of `V` be `k`, and let `Γ_E = Γ`. Then `K/E` is immediate: each nonzero `z ∈ K` has `a ∈ E` with `v(z - a) < v(z)`. -/
theorem isImmediateWithin_univ_of_hasFullValueGroup [Algebra k V] [IsScalarTower k V K]
    (hres : Function.Surjective (algebraMap k (IsLocalRing.ResidueField V)))
    {E : IntermediateField k K} (hE : HasFullValueGroup V E) :
    IsImmediateWithin V (E : Set K) Set.univ := by
  intro z _ hz
  obtain ⟨d, hd, hzd⟩ := hE z hz
  have hd0 : d ≠ 0 := by
    rintro rfl
    rw [map_zero] at hzd
    exact hz ((Valuation.zero_iff _).1 hzd)
  have hvd : V.valuation d ≠ 0 := (Valuation.ne_zero_iff _).2 hd0
  have hy : V.valuation (z / d) = 1 := by
    rw [map_div₀, hzd, div_self hvd]
  obtain ⟨c, hc⟩ := T2ChartStep.exists_valuation_sub_lt_one hres
    ((V.valuation_le_one_iff (z / d)).1 hy.le)
  refine ⟨algebraMap k K c * d, E.mul_mem (E.algebraMap_mem c) hd, ?_⟩
  have heq : (z / d - algebraMap k K c) * d = z - algebraMap k K c * d := by
    rw [sub_mul, div_mul_cancel₀ z hd0]
  rw [← heq, map_mul, hzd]
  calc V.valuation (z / d - algebraMap k K c) * V.valuation d < 1 * V.valuation d :=
        mul_lt_mul_of_pos_right hc (zero_lt_iff.2 hvd)
    _ = V.valuation d := one_mul _

/-- Each value `v(t - e)` with `e ∈ E` is not zero, when `t` is transcendental over `E`. -/
theorem sub_ne_zero_of_transcendental {E : IntermediateField k K} {t : K}
    (ht : Transcendental E t) (e : E) : t - (e : K) ≠ 0 := by
  intro h0
  apply ht
  rw [sub_eq_zero.1 h0]
  exact isAlgebraic_algebraMap e

/-- **No largest element** (Volume 9, Lemma 14.14.6 of the handbook). Let the residue field of `V` be `k`, and let `(E, t)` be a step with the full group. Then the set `ν(t - E)` has no largest element: for each `e₀ ∈ E` there is `e ∈ E` with `v(t - e) < v(t - e₀)`.

The proof uses only `Γ_E = Γ`, the residue field `k` and `t ∉ E`. -/
theorem exists_valuation_sub_lt [Algebra k V] [IsScalarTower k V K]
    (hres : Function.Surjective (algebraMap k (IsLocalRing.ResidueField V)))
    {E : IntermediateField k K} {t : K} (h : IsStepWithFullGroup k V E t) (e₀ : E) :
    ∃ e : E, V.valuation (t - (e : K)) < V.valuation (t - (e₀ : K)) := by
  obtain ⟨a, ha, hlt⟩ := isImmediateWithin_univ_of_hasFullValueGroup hres h.fullValueGroup _
    trivial (sub_ne_zero_of_transcendental h.transcendental e₀)
  refine ⟨e₀ + ⟨a, ha⟩, ?_⟩
  rw [IntermediateField.coe_add, ← sub_sub]
  exact hlt

/-- **No largest element in the kernel K3** (Volume 9, Lemma 14.14.6 of the handbook). The form of `exists_valuation_sub_lt` with the hypotheses of the kernel K3: `k` is algebraically closed and `residueTrdeg k V = 0`. -/
theorem exists_valuation_sub_lt_of_residueTrdeg [IsAlgClosed k] [Algebra k V]
    [IsScalarTower k V K] (h0 : residueTrdeg k V = 0) {E : IntermediateField k K} {t : K}
    (h : IsStepWithFullGroup k V E t) (e₀ : E) :
    ∃ e : E, V.valuation (t - (e : K)) < V.valuation (t - (e₀ : K)) :=
  exists_valuation_sub_lt (algebraMap_residueField_surjective h0) h e₀

end Step

/-! ### Theorem 14.14.7 -/

section TwoCases

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {V : ValuationSubring K}

/-- **The two cases are exclusive** (Volume 9, Theorem 14.14.7 of the handbook, the first claim). Let the residue field of `V` be `k`, and let `(E, t)` be a step with the full group. Then exactly one of these holds: the approximation type of `t` over `E` is transcendental, or it is algebraic. -/
theorem xor_hasTranscendental_isAlgebraic [Algebra k V] [IsScalarTower k V K]
    (hres : Function.Surjective (algebraMap k (IsLocalRing.ResidueField V)))
    {E : IntermediateField k K} {t : K} (h : IsStepWithFullGroup k V E t) :
    Xor (T5Bridge.HasTranscendentalApproximationType V E t)
      (IsAlgebraicApproximationType V E t) := by
  by_cases ha : IsAlgebraicApproximationType V E t
  · exact Or.inr ⟨ha, fun ht => ht.2 ha⟩
  · exact Or.inl ⟨⟨exists_valuation_sub_lt hres h, ha⟩, ha⟩

/-- **Case 1 gives a witness** (Volume 9, Theorem 14.14.7, part 1, of the handbook, with Lemma 3.58.4, part 2). Let `V` have rank one, let `t` be transcendental over `E`, and let the approximation type of `t` over `E` be transcendental. Then `t` is the limit of a pseudo Cauchy sequence in `E` of transcendental type, so `t` is a witness of one step over `E`. -/
theorem isStepOverSubfield_of_hasTranscendentalApproximationType (hdim : ringKrullDim V = 1)
    {E : IntermediateField k K} {t : K} (htr : Transcendental E t)
    (ht : T5Bridge.HasTranscendentalApproximationType V E t) : IsStepOverSubfield V E t := by
  have := T5Bridge.mulArchimedean_valueGroup hdim
  obtain ⟨c, h1, h2, -, -, h5⟩ := T5Bridge.exists_isTranscendentalType ht
  exact ⟨htr, Or.inl ⟨c, ⟨h1, h2, h5⟩⟩⟩

/-- **Case 1 gives the class `D₃`** (Volume 9, Theorem 14.14.7, part 1, of the handbook). Let `V` have rank one, let `(E, t)` be a step with the full group, and let the approximation type of `t` over `E` be transcendental. Then `(E, t)` is a witness, and `(K, V)` is in the class `D₃`. -/
theorem isOneStepOverDimThree_of_hasTranscendentalApproximationType (hdim : ringKrullDim V = 1)
    {E : IntermediateField k K} {t : K} (h : IsStepWithFullGroup k V E t)
    (ht : T5Bridge.HasTranscendentalApproximationType V E t) : IsOneStepOverDimThree k V :=
  ⟨E, t, h.trdeg, isStepOverSubfield_of_hasTranscendentalApproximationType hdim
    h.transcendental ht, h.le_henselization⟩

/-- **A point of the closure has the transcendental type** (Volume 9, the proof of Theorem 14.14.7, part 2, of the handbook). Let `t` be transcendental over `E` and in the closure of `E`. Then the approximation type of `t` over `E` is transcendental. For `f ∈ E[X]` the value `v(f(c))` is `v(f(t)) ≠ 0` when `c` is near `t`, because a polynomial is Lipschitz near `t` (`Singularity.T3PerturbGenerators.exists_valuation_eval_sub_le`). The handbook uses the Taylor formula. The rank is arbitrary. -/
theorem hasTranscendentalApproximationType_of_isApproximatedBy {E : IntermediateField k K}
    {t : K} (htr : Transcendental E t) (hcl : IsApproximatedBy V E.toSubfield t) :
    T5Bridge.HasTranscendentalApproximationType V E t := by
  refine ⟨fun c₀ => ?_, ?_⟩
  · obtain ⟨c, hc, hlt⟩ := hcl _ (sub_ne_zero_of_transcendental htr c₀)
    exact ⟨⟨c, hc⟩, hlt⟩
  · rintro ⟨-, f, hf⟩
    -- The value of `f` is fixed near `t`.
    obtain ⟨c₀, hc₀⟩ : ∃ c₀ : E, ∀ c : E, V.valuation (t - (c : K)) ≤ V.valuation (t - (c₀ : K)) →
        V.valuation ((f.eval c : E) : K) = V.valuation (aeval t f) := by
      rcases eq_or_ne f 0 with rfl | hf0
      · exact ⟨0, fun c _ => by simp⟩
      have hft : aeval t f ≠ 0 := fun h0 => htr ⟨f, hf0, h0⟩
      set g : K[X] := f.map (algebraMap E K) with hg
      have hgt : g.eval t = aeval t f := eval_map_algebraMap f t
      have hgc : ∀ c : E, g.eval (c : K) = ((f.eval c : E) : K) := fun c => by
        rw [hg, eval_map]
        exact eval₂_at_apply (algebraMap E K) c
      obtain ⟨C, hC⟩ := T3PerturbGenerators.exists_valuation_eval_sub_le V.valuation g t
      obtain ⟨a, ha0, hCa⟩ : ∃ a : K, a ≠ 0 ∧ C ≤ V.valuation a := by
        rcases eq_or_ne C 0 with hC0 | hC0
        · exact ⟨1, one_ne_zero, by rw [hC0]; exact zero_le⟩
        · obtain ⟨a, rfl⟩ := V.valuation_surjective C
          exact ⟨a, fun h => hC0 (by rw [h, map_zero]), le_rfl⟩
      have hva : V.valuation a ≠ 0 := (Valuation.ne_zero_iff _).2 ha0
      obtain ⟨c₀, hc₀E, h1, h2⟩ :=
        IsApproximatedBy.exists_lt_two hcl one_ne_zero (div_ne_zero hft ha0)
      refine ⟨⟨c₀, hc₀E⟩, fun c hc => ?_⟩
      have hc' : V.valuation (t - (c : K)) < V.valuation (aeval t f / a) := hc.trans_lt h2
      have hle1 : V.valuation ((c : K) - t) ≤ 1 := by
        rw [Valuation.map_sub_swap]
        exact (hc.trans_lt (by simpa using h1)).le
      have hlip := hC (c : K) hle1
      rw [Valuation.map_sub_swap _ (c : K) t] at hlip
      have hlt : V.valuation (g.eval (c : K) - g.eval t) < V.valuation (g.eval t) := by
        calc V.valuation (g.eval (c : K) - g.eval t)
            ≤ C * V.valuation (t - (c : K)) := hlip
          _ ≤ V.valuation a * V.valuation (t - (c : K)) := mul_le_mul_left hCa _
          _ < V.valuation a * V.valuation (aeval t f / a) :=
              mul_lt_mul_of_pos_left hc' (zero_lt_iff.2 hva)
          _ = V.valuation (g.eval t) := by
              rw [hgt, map_div₀, mul_div_cancel₀ _ hva]
      rw [← hgc, Valuation.map_eq_of_sub_lt _ hlt, hgt]
    obtain ⟨c, c', hc, hc', hne⟩ := hf c₀
    exact hne ((hc₀ c hc).trans (hc₀ c' hc').symm)

/-- **A witness has the transcendental type** (Volume 9, the proof of Theorem 14.14.7, part 2, and of Corollary 14.14.8, part 1, of the handbook). If `t` is a witness of one step over `E`, then the approximation type of `t` over `E` is transcendental. For a limit of a pseudo Cauchy sequence of transcendental type this is Lemma 3.58.4, part 1. For a point of the closure it is `hasTranscendentalApproximationType_of_isApproximatedBy`. The rank is arbitrary. -/
theorem hasTranscendentalApproximationType_of_isStepOverSubfield {E : IntermediateField k K}
    {t : K} (h : IsStepOverSubfield V E t) : T5Bridge.HasTranscendentalApproximationType V E t := by
  rcases h.limit_or_mem_closure with ⟨c, hc⟩ | hcl
  · exact T9ApproximationType.hasTranscendentalApproximationType_of_isTranscendentalPseudoLimit hc
      fun a => hc.exists_lt_valuation_sub a
  · exact hasTranscendentalApproximationType_of_isApproximatedBy h.transcendental hcl

/-- **Case 2 gives no witness** (Volume 9, Theorem 14.14.7, part 2, of the handbook, the first claim). If the approximation type of `t` over `E` is algebraic, then `t` is not a witness of one step over `E`. -/
theorem not_isStepOverSubfield_of_isAlgebraic {E : IntermediateField k K} {t : K}
    (ha : IsAlgebraicApproximationType V E t) : ¬ IsStepOverSubfield V E t := fun h =>
  (hasTranscendentalApproximationType_of_isStepOverSubfield h).2 ha

end TwoCases

/-! ### Theorem 14.14.7, part 2: the henselization -/

section Henselization

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {V : ValuationSubring K}
  {Ω : Type*} [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω]
  [IsScalarTower k K Ω] {W : ValuationSubring Ω}

omit [IsAlgClosed Ω] [Algebra.IsAlgebraic K Ω] in
/-- The image of an element of `E` in `E.map φ`, as an element of `Ω`. -/
theorem coe_equivMap (E : IntermediateField k K) (y : E) :
    ((E.equivMap (IsScalarTower.toAlgHom k K Ω) y : E.map (IsScalarTower.toAlgHom k K Ω)) : Ω) =
      algebraMap K Ω (y : K) := rfl

omit [IsAlgClosed Ω] [Algebra.IsAlgebraic K Ω] in
/-- **The algebraic type goes to `Ω`.** Let `W` extend `V`. If the approximation type of `t` over `E` is algebraic, then the approximation type of the image of `t` in `Ω` over the image of `E` is algebraic. -/
theorem isAlgebraicApproximationType_map (hVW : W.comap (algebraMap K Ω) = V)
    {E : IntermediateField k K} {t : K} (ha : IsAlgebraicApproximationType V E t) :
    IsAlgebraicApproximationType W (E.map (IsScalarTower.toAlgHom k K Ω)) (algebraMap K Ω t) := by
  set ψ := E.equivMap (IsScalarTower.toAlgHom k K Ω)
  have hlt : ∀ a b : K, V.valuation a < V.valuation b ↔
      W.valuation (algebraMap K Ω a) < W.valuation (algebraMap K Ω b) :=
    T1DescentAssembly.valuation_lt_iff_of_comap_eq hVW
  have hle : ∀ a b : K, V.valuation a ≤ V.valuation b ↔
      W.valuation (algebraMap K Ω a) ≤ W.valuation (algebraMap K Ω b) :=
    T1DescentAssembly.valuation_le_iff_of_comap_eq hVW
  have hsub : ∀ y : E, algebraMap K Ω t - ((ψ y : E.map _) : Ω) = algebraMap K Ω (t - (y : K)) :=
    fun y => by rw [coe_equivMap, map_sub]
  obtain ⟨hno, f, hf⟩ := ha
  refine ⟨fun c₀ => ?_, f.map (ψ : E →+* E.map _), fun c₀ => ?_⟩
  · obtain ⟨c, hc⟩ := hno (ψ.symm c₀)
    refine ⟨ψ c, ?_⟩
    have := (hlt _ _).1 hc
    rwa [← hsub, ← hsub, AlgEquiv.apply_symm_apply] at this
  · obtain ⟨c, c', hc, hc', hne⟩ := hf (ψ.symm c₀)
    have hev : ∀ y : E, (((f.map (ψ : E →+* E.map _)).eval (ψ y) : E.map _) : Ω) =
        algebraMap K Ω ((f.eval y : E) : K) := fun y => by
      have h := Polynomial.eval₂_at_apply (p := f)
        (ψ : E →+* E.map (IsScalarTower.toAlgHom k K Ω)) y
      rw [eval_map]
      exact (congrArg (fun z : E.map (IsScalarTower.toAlgHom k K Ω) => (z : Ω)) h).trans
        (coe_equivMap E _)
    refine ⟨ψ c, ψ c', ?_, ?_, ?_⟩
    · have := (hle _ _).1 hc
      rwa [← hsub, ← hsub, AlgEquiv.apply_symm_apply] at this
    · have := (hle _ _).1 hc'
      rwa [← hsub, ← hsub, AlgEquiv.apply_symm_apply] at this
    · rw [hev, hev]
      intro heq
      exact hne (le_antisymm ((hle _ _).2 heq.le) ((hle _ _).2 heq.ge))

omit [IsAlgClosed Ω] [Algebra.IsAlgebraic K Ω] in
/-- **The transcendence goes to `Ω`.** If `t` is transcendental over `E`, then the image of `t` in `Ω` is transcendental over the image of `E`. -/
theorem transcendental_map {E : IntermediateField k K} {t : K} (ht : Transcendental E t) :
    Transcendental (E.map (IsScalarTower.toAlgHom k K Ω)) (algebraMap K Ω t) := by
  set ψ := E.equivMap (IsScalarTower.toAlgHom k K Ω)
  rintro ⟨p, hp0, hp⟩
  apply ht
  refine ⟨p.map (ψ.symm : E.map _ →+* E), (Polynomial.map_ne_zero_iff ψ.symm.injective).2 hp0, ?_⟩
  apply (algebraMap K Ω).injective
  rw [map_zero, ← hp, aeval_def, aeval_def, hom_eval₂, eval₂_map]
  have hcomp : ((algebraMap K Ω).comp (algebraMap E K)).comp (ψ.symm : E.map _ →+* E) =
      algebraMap (E.map (IsScalarTower.toAlgHom k K Ω)) Ω := by
    ext y
    obtain ⟨x, rfl⟩ := ψ.surjective y
    show algebraMap K Ω ((ψ.symm (ψ x) : E) : K) = ((ψ x : E.map _) : Ω)
    rw [AlgEquiv.symm_apply_apply]
    exact (coe_equivMap E x).symm
  rw [hcomp]

omit [Algebra k K] [IsScalarTower k K Ω] in
/-- **Case 2 inside `Ω`.** Let `Ω` be algebraically closed and algebraic over `K`, and let `W ∩ K` have rank one. Let `E` be an intermediate field of `Ω/k`, let `t ∈ Ω` be transcendental over `E`, and let the approximation type of `t` over `E` be algebraic. Then the henselization `E^h` of `E` in `Ω` is not algebraically maximal in `Ω`. -/
theorem not_isAlgebraicallyMaximalIn_of_isAlgebraic
    (hdim : ringKrullDim (W.comap (algebraMap K Ω)) = 1) (E : IntermediateField k Ω) {t : Ω}
    (htr : Transcendental E t) (ha : IsAlgebraicApproximationType W E t) :
    ¬ IsAlgebraicallyMaximalIn (henselizationOver (F := E) W) W.valuation := by
  intro hmax
  have htH : t ∉ henselizationOver (F := E) W := by
    intro hmem
    have halg : IsAlgebraic E (⟨t, hmem⟩ : henselizationOver (F := E) W) :=
      (T9Henselization.isAlgebraic_henselizationOver (E := E) W).isAlgebraic _
    exact htr (IntermediateField.isAlgebraic_iff.1 halg)
  have hrange := T9ApproximationType.range_valuation_sub_henselization W hdim E htH
  have hno : ∀ b : henselizationOver (F := E) W, ∃ a : henselizationOver (F := E) W,
      W.valuation (t - algebraMap (henselizationOver (F := E) W) Ω a) <
        W.valuation (t - algebraMap (henselizationOver (F := E) W) Ω b) := by
    intro b
    have hb : W.valuation (t - (b : Ω)) ∈
        Set.range (fun c : E => W.valuation (t - (c : Ω))) := by
      rw [hrange]
      exact ⟨b, rfl⟩
    obtain ⟨c₀, hc₀⟩ := hb
    obtain ⟨c, hc⟩ := ha.1 c₀
    refine ⟨⟨algebraMap E Ω c, (henselizationOver (F := E) W).algebraMap_mem c⟩, ?_⟩
    show W.valuation (t - algebraMap E Ω c) < W.valuation (t - (b : Ω))
    rw [← hc₀]
    exact hc
  have htH' : T5Bridge.HasTranscendentalApproximationType W (henselizationOver (F := E) W) t := by
    refine ⟨fun b => hno b, ?_⟩
    rintro ⟨-, f, hf⟩
    obtain ⟨a₀, h₀⟩ := eventually_approxFilter_iff.1
      (eventually_valuation_eval_eq_of_isAlgebraicallyMaximalIn hmax hno f)
    obtain ⟨a₁, ha₁⟩ := hno a₀
    obtain ⟨c, c', hc, hc', hne⟩ := hf a₁
    exact hne ((h₀ c (hc.trans_lt ha₁)).trans (h₀ c' (hc'.trans_lt ha₁)).symm)
  exact ((T9ApproximationType.hasTranscendentalApproximationType_henselization_iff W hdim E
    t).2 htH').2 ha

/-- **Case 2: the henselization is not algebraically maximal** (Volume 9, Theorem 14.14.7, part 2, of the handbook, the last claim). Let `Ω` be algebraically closed and algebraic over `K`, let `W` extend `V`, and let `V` have rank one. Let `t` be transcendental over `E`, and let the approximation type of `t` over `E` be algebraic. Then the henselization `E^h` of the image of `E` in `Ω` is not algebraically maximal in `Ω`: some intermediate field of `Ω/E^h` that is algebraic and immediate over `E^h` is not `E^h`.

The handbook proves this with the theorem of Kaplansky (Theorem 4.2.6). The Lean proof uses the converse direction: over an algebraically maximal base each polynomial has a fixed value near `t` (`Singularity.eventually_valuation_eval_eq_of_isAlgebraicallyMaximalIn`), so the approximation type over `E^h` would be transcendental, and by Lemma 3.58.5, part 2, also over `E`. -/
theorem not_isAlgebraicallyMaximalIn_henselization (hVW : W.comap (algebraMap K Ω) = V)
    (hdim : ringKrullDim V = 1) {E : IntermediateField k K} {t : K} (htr : Transcendental E t)
    (ha : IsAlgebraicApproximationType V E t) :
    ¬ IsAlgebraicallyMaximalIn
      (henselizationOver (F := E.map (IsScalarTower.toAlgHom k K Ω)) W) W.valuation :=
  not_isAlgebraicallyMaximalIn_of_isAlgebraic (by rw [hVW]; exact hdim) _ (transcendental_map htr)
    (isAlgebraicApproximationType_map hVW ha)

end Henselization

/-! ### Corollary 14.14.8 -/

section ClassD3

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {V : ValuationSubring K}

/-- **A witness is a step with the full group** (Volume 9, Lemma 14.9.4, part 2, and the proof of Corollary 14.14.8, part 1, of the handbook). Let `K` be a function field over `k`, and let `V` have rank one. If `(K, V)` is in the class `D₃`, then `(K, V)` has a step with the full group `(E, t)` such that the approximation type of `t` over `E` is transcendental. -/
theorem exists_isStepWithFullGroup_of_isOneStepOverDimThree (hdim : ringKrullDim V = 1)
    (hK : IsFunctionField k K) (hD : IsOneStepOverDimThree k V) :
    ∃ (E : IntermediateField k K) (t : K),
      IsStepWithFullGroup k V E t ∧ T5Bridge.HasTranscendentalApproximationType V E t := by
  obtain ⟨E, t, hE, hstep, W, hVW, hle⟩ := hD
  exact ⟨E, t, ⟨hE, hstep.transcendental, ⟨W, hVW, hle⟩,
    hasFullValueGroup_of_isImmediateWithin (isImmediateWithin_univ hVW hdim hK hstep hle)⟩,
    hasTranscendentalApproximationType_of_isStepOverSubfield hstep⟩

/-- **The class `D₃` through steps with the full group** (Volume 9, Corollary 14.14.8, part 1, of the handbook). Let `K` be a function field over `k`, and let `V` have rank one. Then `(K, V)` is in the class `D₃` if and only if it has a step with the full group `(E, t)` such that the approximation type of `t` over `E` is transcendental. -/
theorem isOneStepOverDimThree_iff (hdim : ringKrullDim V = 1) (hK : IsFunctionField k K) :
    IsOneStepOverDimThree k V ↔ ∃ (E : IntermediateField k K) (t : K),
      IsStepWithFullGroup k V E t ∧ T5Bridge.HasTranscendentalApproximationType V E t :=
  ⟨exists_isStepWithFullGroup_of_isOneStepOverDimThree hdim hK,
    fun ⟨_, _, h, ht⟩ => isOneStepOverDimThree_of_hasTranscendentalApproximationType hdim h ht⟩

/-- **An algebraically maximal henselization gives the class `D₃`** (Volume 9, Corollary 14.14.8, part 2, of the handbook, the claim on `D₃`). Let the residue field of `V` be `k`, and let `V` have rank one. Let `(E, t)` be a step with the full group, and let the henselization `E^h` of the image of `E` in `Ω` be algebraically maximal for some extension `W` of `V`. Then `(K, V)` is in the class `D₃`. -/
theorem isOneStepOverDimThree_of_isAlgebraicallyMaximalIn [Algebra k V] [IsScalarTower k V K]
    {Ω : Type*} [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω]
    [IsScalarTower k K Ω] {W : ValuationSubring Ω} (hVW : W.comap (algebraMap K Ω) = V)
    (hres : Function.Surjective (algebraMap k (IsLocalRing.ResidueField V)))
    (hdim : ringKrullDim V = 1) {E : IntermediateField k K} {t : K}
    (h : IsStepWithFullGroup k V E t)
    (hmax : IsAlgebraicallyMaximalIn
      (henselizationOver (F := E.map (IsScalarTower.toAlgHom k K Ω)) W) W.valuation) :
    IsOneStepOverDimThree k V := by
  rcases xor_hasTranscendental_isAlgebraic hres h with ⟨ht, -⟩ | ⟨ha, -⟩
  · exact isOneStepOverDimThree_of_hasTranscendentalApproximationType hdim h ht
  · exact absurd hmax (not_isAlgebraicallyMaximalIn_henselization hVW hdim h.transcendental ha)

/-- **An algebraically maximal henselization gives local uniformization** (Volume 9, Corollary 14.14.8, part 2, of the handbook, the claim on local uniformization). With the hypotheses of `isOneStepOverDimThree_of_isAlgebraicallyMaximalIn`, let `K` be a function field over `k`. Theorem 3.48.7 for the subfields (`Singularity.T0KernelThreeStep.PropertyMTrdegThreeSubfield`) gives local uniformization of `V`. Theorem 3.48.7 is not in Lean, so it is the hypothesis `hM3`. -/
theorem hasLocalUniformization_of_isAlgebraicallyMaximalIn [Algebra k V] [IsScalarTower k V K]
    (hM3 : PropertyMTrdegThreeSubfield.{u}) (hK : IsFunctionField k K)
    {Ω : Type*} [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω]
    [IsScalarTower k K Ω] {W : ValuationSubring Ω} (hVW : W.comap (algebraMap K Ω) = V)
    (hres : Function.Surjective (algebraMap k (IsLocalRing.ResidueField V)))
    (hdim : ringKrullDim V = 1) {E : IntermediateField k K} {t : K}
    (h : IsStepWithFullGroup k V E t)
    (hmax : IsAlgebraicallyMaximalIn
      (henselizationOver (F := E.map (IsScalarTower.toAlgHom k K Ω)) W) W.valuation) :
    HasLocalUniformization k V := by
  obtain ⟨E₁, t₁, hE₁, hstep, W₁, hVW₁, hle⟩ :=
    isOneStepOverDimThree_of_isAlgebraicallyMaximalIn hVW hres hdim h hmax
  exact (hasPropertyM_and_hasLocalUniformization hVW₁ hdim hK hstep hle
    (hM3 k K hK V E₁ hE₁)).2

/-- **Outside `D₃` each step has a defect** (Volume 9, Corollary 14.14.8, part 3, of the handbook). Let the residue field of `V` be `k`, and let `V` have rank one. If `(K, V)` is not in the class `D₃`, then for each step with the full group `(E, t)` the approximation type of `t` over `E` is algebraic, and for each extension `W` of `V` to an algebraically closed field `Ω` algebraic over `K`, the henselization `E^h` of the image of `E` is not algebraically maximal. -/
theorem isAlgebraic_and_not_isAlgebraicallyMaximalIn_of_not_isOneStepOverDimThree
    [Algebra k V] [IsScalarTower k V K]
    (hres : Function.Surjective (algebraMap k (IsLocalRing.ResidueField V)))
    (hdim : ringKrullDim V = 1) (hD : ¬ IsOneStepOverDimThree k V) {E : IntermediateField k K}
    {t : K} (h : IsStepWithFullGroup k V E t) :
    IsAlgebraicApproximationType V E t ∧
      ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]
        [Algebra k Ω] [IsScalarTower k K Ω] (W : ValuationSubring Ω),
        W.comap (algebraMap K Ω) = V →
          ¬ IsAlgebraicallyMaximalIn
            (henselizationOver (F := E.map (IsScalarTower.toAlgHom k K Ω)) W) W.valuation := by
  have ha : IsAlgebraicApproximationType V E t := by
    rcases xor_hasTranscendental_isAlgebraic hres h with ⟨ht, -⟩ | ⟨ha, -⟩
    · exact absurd (isOneStepOverDimThree_of_hasTranscendentalApproximationType hdim h ht) hD
    · exact ha
  exact ⟨ha, fun Ω _ _ _ _ _ _ W hVW =>
    not_isAlgebraicallyMaximalIn_henselization hVW hdim h.transcendental ha⟩

end ClassD3

/-! ### Lemma 14.14.9: twisting a Hahn field by a character -/

namespace HahnTwist

variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] {k : Type*} [Field k]
  (χ : AddChar G k)

omit [LinearOrder G] [IsOrderedAddMonoid G] in
/-- A character has no zero value: `χ(g) χ(-g) = χ(0) = 1`. -/
theorem ne_zero (g : G) : χ g ≠ 0 := by
  intro h
  have := χ.map_add_eq_mul g (-g)
  rw [add_neg_cancel, χ.map_zero_eq_one, h, zero_mul] at this
  exact one_ne_zero this

/-- The coefficients `χ(g) c_g` of the twisted series. -/
noncomputable def twistFun (x : HahnSeries G k) : HahnSeries G k where
  coeff g := χ g * x.coeff g
  isPWO_support' := x.isPWO_support.mono fun g hg => by
    simp only [Function.mem_support] at hg ⊢
    exact right_ne_zero_of_mul hg

omit [IsOrderedAddMonoid G] in
@[simp]
theorem coeff_twistFun (x : HahnSeries G k) (g : G) : (twistFun χ x).coeff g = χ g * x.coeff g :=
  rfl

omit [IsOrderedAddMonoid G] in
/-- The twist keeps the support. -/
theorem support_twistFun (x : HahnSeries G k) : (twistFun χ x).support = x.support := by
  ext g
  simp only [HahnSeries.mem_support, coeff_twistFun]
  exact ⟨fun h => right_ne_zero_of_mul h, fun h => mul_ne_zero (ne_zero χ g) h⟩

omit [IsOrderedAddMonoid G] in
theorem twistFun_add (x y : HahnSeries G k) : twistFun χ (x + y) = twistFun χ x + twistFun χ y := by
  ext g
  simp only [coeff_twistFun, HahnSeries.coeff_add, mul_add]

theorem twistFun_mul (x y : HahnSeries G k) : twistFun χ (x * y) = twistFun χ x * twistFun χ y := by
  ext g
  have key : ∀ (s t : Set G) (hs : s.IsPWO) (ht : t.IsPWO), s = x.support → t = y.support →
      Finset.antidiagonal hs ht g = Finset.antidiagonal x.isPWO_support y.isPWO_support g := by
    rintro s t hs ht rfl rfl
    rfl
  rw [coeff_twistFun, HahnSeries.coeff_mul, HahnSeries.coeff_mul,
    key _ _ (twistFun χ x).isPWO_support (twistFun χ y).isPWO_support (support_twistFun χ x)
      (support_twistFun χ y), Finset.mul_sum]
  refine Finset.sum_congr rfl fun ij hij => ?_
  have hsum : ij.1 + ij.2 = g := (Finset.mem_antidiagonal.1 hij).2.2
  rw [coeff_twistFun, coeff_twistFun, ← hsum, χ.map_add_eq_mul]
  ring

omit [IsOrderedAddMonoid G] in
theorem twistFun_one : twistFun χ (1 : HahnSeries G k) = 1 := by
  ext g
  rw [coeff_twistFun, HahnSeries.coeff_one]
  split_ifs with h
  · rw [h, χ.map_zero_eq_one, one_mul]
  · rw [mul_zero]

omit [IsOrderedAddMonoid G] in
theorem twistFun_twistFun_neg (x : HahnSeries G k) :
    twistFun (χ.compAddMonoidHom (negAddMonoidHom)) (twistFun χ x) = x := by
  ext g
  simp only [coeff_twistFun, AddChar.compAddMonoidHom_apply, negAddMonoidHom_apply]
  rw [← mul_assoc, ← χ.map_add_eq_mul, neg_add_cancel, χ.map_zero_eq_one, one_mul]

omit [IsOrderedAddMonoid G] in
theorem twistFun_neg_twistFun (x : HahnSeries G k) :
    twistFun χ (twistFun (χ.compAddMonoidHom (negAddMonoidHom)) x) = x := by
  ext g
  simp only [coeff_twistFun, AddChar.compAddMonoidHom_apply, negAddMonoidHom_apply]
  rw [← mul_assoc, ← χ.map_add_eq_mul, add_neg_cancel, χ.map_zero_eq_one, one_mul]

/-- **Twisting a Hahn field by a character** (Volume 9, Lemma 14.14.9 of the handbook, the first claim). Let `χ : G → k^×` be a homomorphism, here an additive character `χ : AddChar G k`. Then `σ_χ(∑ c_g u^g) = ∑ χ(g) c_g u^g` is an automorphism of the Hahn field `k((u^G))` over `k`. Its inverse is the twist by `g ↦ χ(-g)`. -/
noncomputable def twist : HahnSeries G k ≃ₐ[k] HahnSeries G k where
  toFun := twistFun χ
  invFun := twistFun (χ.compAddMonoidHom negAddMonoidHom)
  left_inv := twistFun_twistFun_neg χ
  right_inv := twistFun_neg_twistFun χ
  map_mul' := twistFun_mul χ
  map_add' := twistFun_add χ
  commutes' c := by
    ext g
    rw [coeff_twistFun, HahnSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      HahnSeries.C_apply, HahnSeries.coeff_single]
    split_ifs with h
    · rw [h, χ.map_zero_eq_one, one_mul]
    · rw [mul_zero]

@[simp]
theorem coeff_twist (x : HahnSeries G k) (g : G) : (twist χ x).coeff g = χ g * x.coeff g := rfl

/-- The twist keeps the support. -/
theorem support_twist (x : HahnSeries G k) : (twist χ x).support = x.support :=
  support_twistFun χ x

/-- **The twist keeps the valuation** (Volume 9, Lemma 14.14.9 of the handbook, the claim `ν ∘ σ_χ = ν`). The order of `σ_χ(x)` is the order of `x`. -/
theorem orderTop_twist (x : HahnSeries G k) : (twist χ x).orderTop = x.orderTop := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [map_zero]
  rw [HahnSeries.orderTop_of_ne_zero hx]
  apply HahnSeries.orderTop_eq_of_le
  · rw [support_twist]
    exact x.isWF_support.min_mem _
  · intro g' hg'
    rw [support_twist] at hg'
    exact x.isWF_support.min_le _ hg'

/-- **The twist keeps the valuation** (Volume 9, Lemma 14.14.9 of the handbook). The additive valuation `HahnSeries.addVal` of the Hahn field is invariant under `σ_χ`. -/
theorem addVal_twist (x : HahnSeries G k) :
    HahnSeries.addVal G k (twist χ x) = HahnSeries.addVal G k x := by
  rw [HahnSeries.addVal_apply, HahnSeries.addVal_apply, orderTop_twist]

/-- **The twist fixes `H_{G₁}`** (Volume 9, Lemma 14.14.9 of the handbook, the last claim). If `χ` is trivial on a subgroup `G₁` of `G`, then `σ_χ` fixes each series with support in `G₁`. -/
theorem twist_eq_self (G₁ : AddSubgroup G) (hχ : ∀ g ∈ G₁, χ g = 1) {x : HahnSeries G k}
    (hx : x.support ⊆ G₁) : twist χ x = x := by
  ext g
  rw [coeff_twist]
  by_cases hg : g ∈ x.support
  · rw [hχ g (hx hg), one_mul]
  · rw [HahnSeries.mem_support, not_not] at hg
    rw [hg, mul_zero]

end HahnTwist

/-! ### Definition 14.14.17 and Proposition 14.14.18 -/

section Halves

/-- **The pairs of a part of kernel K3 outside `D₃`** (Volume 9, Definition 14.9.8 of the handbook, parts 1 and 2). For `r = 1` this is K3.a, and for `r = 2` it is K3.b. The pairs are the valuations `V` of a function field `K` of transcendence degree 4 over an algebraically closed field `k` of characteristic `p`, of rank one, with residue field algebraic over `k`, rational rank `r` and a value group that is not finitely generated, that are not in the complete case and not in the class `D₃`. The statement says that each of them has local uniformization. It is a definition of a proposition, not an axiom. It is open. -/
def KernelThreePartOutside (p r : ℕ) : Prop :=
  ∀ (k K : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K],
    IsFunctionField k K → Algebra.trdeg k K = 4 →
      ∀ (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K],
        ringKrullDim V = 1 → residueTrdeg k V = 0 → rationalRank V = r →
          ¬ Module.Finite ℤ (Additive V.ValueGroupˣ) → ¬ IsCompleteCase k V →
            ¬ IsOneStepOverDimThree k V → HasLocalUniformization k V

/-- **The wild half** (Volume 9, Definition 14.14.17, parts 1 and 3, of the handbook). The statement `KernelThreePartOutside p r` for the pairs that have a step with the full group. It is a definition of a proposition, not an axiom. It is open. -/
def KernelThreePartWild (p r : ℕ) : Prop :=
  ∀ (k K : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K],
    IsFunctionField k K → Algebra.trdeg k K = 4 →
      ∀ (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K],
        ringKrullDim V = 1 → residueTrdeg k V = 0 → rationalRank V = r →
          ¬ Module.Finite ℤ (Additive V.ValueGroupˣ) → ¬ IsCompleteCase k V →
            ¬ IsOneStepOverDimThree k V →
              (∃ (E : IntermediateField k K) (t : K), IsStepWithFullGroup k V E t) →
                HasLocalUniformization k V

/-- **The half with no full group** (Volume 9, Definition 14.14.17, parts 2 and 3, of the handbook). Local uniformization for the pairs of the part that have no step with the full group. Such a pair is not in `D₃` (`exists_isStepWithFullGroup_of_isOneStepOverDimThree`), so the statement does not ask it. It is a definition of a proposition, not an axiom. It is open. -/
def KernelThreePartNoFull (p r : ℕ) : Prop :=
  ∀ (k K : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K],
    IsFunctionField k K → Algebra.trdeg k K = 4 →
      ∀ (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K],
        ringKrullDim V = 1 → residueTrdeg k V = 0 → rationalRank V = r →
          ¬ Module.Finite ℤ (Additive V.ValueGroupˣ) → ¬ IsCompleteCase k V →
            ¬ (∃ (E : IntermediateField k K) (t : K), IsStepWithFullGroup k V E t) →
              HasLocalUniformization k V

/-- **The halves give the part** (Volume 9, Proposition 14.14.18 of the handbook, for a part with a value group that is not finitely generated). `KernelThreePartOutside p r` holds if and only if its wild half and its half with no full group hold. -/
theorem kernelThreePartOutside_iff (p r : ℕ) :
    KernelThreePartOutside.{u} p r ↔ KernelThreePartWild.{u} p r ∧ KernelThreePartNoFull.{u} p r := by
  constructor
  · intro H
    refine ⟨fun k K _ _ _ _ _ hK hdeg V _ _ hdim h0 hr hfg hc hD _ =>
      H k K hK hdeg V hdim h0 hr hfg hc hD, fun k K _ _ _ _ _ hK hdeg V _ _ hdim h0 hr hfg hc hno =>
      H k K hK hdeg V hdim h0 hr hfg hc fun hD => hno ?_⟩
    obtain ⟨E, t, h, -⟩ := exists_isStepWithFullGroup_of_isOneStepOverDimThree hdim hK hD
    exact ⟨E, t, h⟩
  · rintro ⟨hw, hnf⟩ k K _ _ _ _ _ hK hdeg V _ _ hdim h0 hr hfg hc hD
    by_cases hs : ∃ (E : IntermediateField k K) (t : K), IsStepWithFullGroup k V E t
    · exact hw k K hK hdeg V hdim h0 hr hfg hc hD hs
    · exact hnf k K hK hdeg V hdim h0 hr hfg hc hs

/-- **K3.a** (Volume 9, Definition 14.9.8, part 1, of the handbook): part 1 of kernel K3 (`r = 1`, the cell `(1, 3)`) outside `D₃`. It is a definition of a proposition, not an axiom. It is open. -/
abbrev KernelThreeA (p : ℕ) : Prop := KernelThreePartOutside.{u} p 1

/-- **K3.b** (Volume 9, Definition 14.9.8, part 2, of the handbook): part 2 of kernel K3 (`r = 2`, the value group not finitely generated, the cell `(2, 2)`) outside `D₃`. It is a definition of a proposition, not an axiom. It is open. -/
abbrev KernelThreeB (p : ℕ) : Prop := KernelThreePartOutside.{u} p 2

/-- **K3.a^w** (Volume 9, Definition 14.14.17, part 1, of the handbook). It is open. -/
abbrev KernelThreeAWild (p : ℕ) : Prop := KernelThreePartWild.{u} p 1

/-- **K3.a^nf** (Volume 9, Definition 14.14.17, part 2, of the handbook). It is open. -/
abbrev KernelThreeANoFull (p : ℕ) : Prop := KernelThreePartNoFull.{u} p 1

/-- **K3.b^w** (Volume 9, Definition 14.14.17, part 3, of the handbook). It is open. -/
abbrev KernelThreeBWild (p : ℕ) : Prop := KernelThreePartWild.{u} p 2

/-- **K3.b^nf** (Volume 9, Definition 14.14.17, part 3, of the handbook). It is open. -/
abbrev KernelThreeBNoFull (p : ℕ) : Prop := KernelThreePartNoFull.{u} p 2

/-- **K3.a from its halves** (Volume 9, Proposition 14.14.18 of the handbook, for `x = a`). K3.a holds if and only if K3.a^w and K3.a^nf hold. -/
theorem kernelThreeA_iff (p : ℕ) :
    KernelThreeA.{u} p ↔ KernelThreeAWild.{u} p ∧ KernelThreeANoFull.{u} p :=
  kernelThreePartOutside_iff p 1

/-- **K3.b from its halves** (Volume 9, Proposition 14.14.18 of the handbook, for `x = b`). K3.b holds if and only if K3.b^w and K3.b^nf hold. -/
theorem kernelThreeB_iff (p : ℕ) :
    KernelThreeB.{u} p ↔ KernelThreeBWild.{u} p ∧ KernelThreeBNoFull.{u} p :=
  kernelThreePartOutside_iff p 2

end Halves

end T0TestValuations

end Singularity
