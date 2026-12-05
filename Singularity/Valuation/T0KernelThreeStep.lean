/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.CompletionPrinciple
import Singularity.Valuation.T9Family
import Singularity.Valuation.T6Statements

/-!
# One step over dimension three in the kernel K3

This file is part of the Lean work on Target T0 (milestone S17, issue #702). It proves Volume 9, Lemma 14.9.4 of the handbook, parts 1 and 2, with the property M of the subfield as a named hypothesis. It also proves part 3 in the vocabulary of the kernel K3 (`Singularity.LocalUniformizationNotCompleteCell`). Target T0 is resolution of singularities in characteristic `p` and dimension 4. It is open. This file does not prove it, and it does not prove the kernel K3.

## The statement

Let `K` be a function field over `k`, and let `V` be a valuation of `K` of rank one. Let `E` be an intermediate field of `K/k`, and let `t ∈ K` be transcendental over `E` (Definition 14.9.3 of the handbook). Let `t` be a limit of a pseudo Cauchy sequence in `E` of transcendental type, or let `t` be in the closure of `E` (each value has an element of `E` that is nearer to `t`). Let `K` lie in the henselization of `E(t) = k(E ∪ {t})`. If `E` has the property M, then:

1. `K` has the property M, and `V` has local uniformization (Lemma 14.9.4, part 1).
2. `K` is immediate over `E` (Lemma 14.9.4, part 2).

In the handbook, M(`E`) comes from Theorem 3.48.7, because `E` has transcendence degree 3. Theorem 3.48.7 is not in Lean. So M(`E`) is the hypothesis `hM` of the main results, and the statement `PropertyMTrdegThreeSubfield` is Theorem 3.48.7 for the subfields of a function field. It is a definition of a proposition, not an axiom.

## Main results

* `IsApproximatedBy`, `approxSubfield`: the closure of a subfield. It is a subfield.
* `IsStepOverSubfield`: the witness of Definition 14.9.3, part 1.
* `isStepOverSubfield_of_family`: a limit of a pseudo Cauchy family of transcendental type, with each index set, gives a witness in rank one.
* `hasPropertyM_adjoin_insert_of_mem_closure`: the dense step (Proposition 3.45.10 for one variable, inside `K`).
* `hasPropertyM_adjoin_insert_of_step`: M goes from `E` to `E(t)` (Theorem 3.58.7 or the dense step).
* `hasPropertyM_and_hasLocalUniformization`: Lemma 14.9.4, part 1.
* `isImmediateWithin_univ`: Lemma 14.9.4, part 2.
* `IsOneStepOverDimThree`: the class `D₃` of Definition 14.9.3.
* `localUniformizationNotCompleteCellOneStep_of_propertyM`: Lemma 14.9.4, part 3. Theorem 3.48.7 gives local uniformization for each valuation of the kernel K3 in the class `D₃`.

## The proof

The step from `E` to `E(t)` is `Singularity.T9Tower.hasPropertyM_adjoin_insert` (Theorem 3.58.7, Target T9) for a limit of a pseudo Cauchy sequence. For a point of the closure, the closure of `E` is a subfield (`approxSubfield`), so `E` is dense in `E(t)`, and `Singularity.CompletionPrinciple.hasPropertyM_of_transcendental` (Proposition 3.45.10 for one variable) applies. The step from `E(t)` to `K` is `Singularity.T9Tower.hasPropertyM_of_le_henselization` (Lemmas 3.45.8 and 3.45.6 in rank one). For part 2, the step `E(t)|E` is immediate by `Singularity.T9Tower.isImmediateWithin_adjoin_insert` or by the density, `E(t)` is dense in `K` by `Singularity.T2Assembly.finite_separable_dense_of_le_henselization`, and a tower of immediate extensions is immediate.

## The scope

* M(`E`) is a hypothesis. The handbook gets it from Theorem 3.48.7, with the cited input [CP19, Theorem 1.1] and [CJS20, Corollary 0.4].
* The pseudo Cauchy sequence of the witness is indexed by `ℕ`. In rank one this is no restriction (`isStepOverSubfield_of_family`).
* The kernel K3 is open. The class `D₃` is a part of it. We know no test for the class `D₃`.

## References

* The handbook, Volume 9, Section 14.9, Definition 14.9.3 and Lemma 14.9.4, Section 3.58 (Theorem 3.58.7) and Section 3.45 (Lemmas 3.45.6 and 3.45.8, Proposition 3.45.10).
-/

open Polynomial

namespace Singularity

namespace T0KernelThreeStep

universe u

section Closure

variable {K : Type*} [Field K] (V : ValuationSubring K)

/-- **A point of the closure.** The element `z` of `K` is in the closure of the subfield `E` for `V` if for each nonzero `y ∈ K` there is `c ∈ E` with `v(z - c) < v(y)`. -/
def IsApproximatedBy (E : Subfield K) (z : K) : Prop :=
  ∀ y : K, y ≠ 0 → ∃ c ∈ E, V.valuation (z - c) < V.valuation y

variable {V} {E : Subfield K} {z w : K}

namespace IsApproximatedBy

/-- Each element of `E` is in the closure of `E`. -/
theorem of_mem (hz : z ∈ E) : IsApproximatedBy V E z := fun y hy =>
  ⟨z, hz, by rw [sub_self, Valuation.map_zero]; exact (Valuation.pos_iff _).mpr hy⟩

/-- One element of `E` is near `z` for two values. -/
theorem exists_lt_two (hz : IsApproximatedBy V E z) {y₁ y₂ : K} (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0) :
    ∃ c ∈ E, V.valuation (z - c) < V.valuation y₁ ∧ V.valuation (z - c) < V.valuation y₂ := by
  rcases le_total (V.valuation y₁) (V.valuation y₂) with h | h
  · obtain ⟨c, hc, hlt⟩ := hz y₁ hy₁
    exact ⟨c, hc, hlt, hlt.trans_le h⟩
  · obtain ⟨c, hc, hlt⟩ := hz y₂ hy₂
    exact ⟨c, hc, hlt.trans_le h, hlt⟩

/-- The closure is closed under the sum. -/
theorem add (hz : IsApproximatedBy V E z) (hw : IsApproximatedBy V E w) :
    IsApproximatedBy V E (z + w) := by
  intro y hy
  obtain ⟨c, hc, h₁⟩ := hz y hy
  obtain ⟨d, hd, h₂⟩ := hw y hy
  refine ⟨c + d, E.add_mem hc hd, ?_⟩
  rw [show z + w - (c + d) = (z - c) + (w - d) by ring]
  exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt h₁ h₂)

/-- The closure is closed under the negative. -/
theorem neg (hz : IsApproximatedBy V E z) : IsApproximatedBy V E (-z) := by
  intro y hy
  obtain ⟨c, hc, h⟩ := hz y hy
  refine ⟨-c, E.neg_mem hc, ?_⟩
  rw [show -z - -c = -(z - c) by ring, Valuation.map_neg]
  exact h

/-- The closure is closed under the product. -/
theorem mul (hz : IsApproximatedBy V E z) (hw : IsApproximatedBy V E w) :
    IsApproximatedBy V E (z * w) := by
  intro y hy
  by_cases hz0 : z = 0
  · refine ⟨0, E.zero_mem, ?_⟩
    rw [hz0, zero_mul, sub_zero, Valuation.map_zero]
    exact (Valuation.pos_iff _).mpr hy
  by_cases hw0 : w = 0
  · refine ⟨0, E.zero_mem, ?_⟩
    rw [hw0, mul_zero, sub_zero, Valuation.map_zero]
    exact (Valuation.pos_iff _).mpr hy
  obtain ⟨f, hf, hf₁, hf₂⟩ := hw.exists_lt_two hw0 (div_ne_zero hy hz0)
  have hvf : V.valuation f = V.valuation w := by
    have := Valuation.map_sub_eq_of_lt_left _ hf₁
    rwa [sub_sub_cancel] at this
  have hf0 : f ≠ 0 := fun h0 =>
    hw0 ((Valuation.zero_iff _).mp (by rw [← hvf, h0, Valuation.map_zero]))
  obtain ⟨e, he, he₁⟩ := hz (y / w) (div_ne_zero hy hw0)
  refine ⟨e * f, E.mul_mem he hf, ?_⟩
  rw [show z * w - e * f = z * (w - f) + f * (z - e) by ring]
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
  · exact CompletionPrinciple.valuation_mul_lt_of_lt_div hz0 hf₂
  · refine CompletionPrinciple.valuation_mul_lt_of_lt_div hf0 ?_
    rw [map_div₀, hvf, ← map_div₀]
    exact he₁

/-- The closure is closed under the inverse. -/
theorem inv (hz : IsApproximatedBy V E z) : IsApproximatedBy V E z⁻¹ := by
  by_cases hz0 : z = 0
  · rw [hz0, inv_zero]
    exact of_mem E.zero_mem
  intro y hy
  obtain ⟨e, he, h₁, h₂⟩ := hz.exists_lt_two hz0 (mul_ne_zero (mul_ne_zero hz0 hz0) hy)
  have hve : V.valuation e = V.valuation z := by
    have := Valuation.map_sub_eq_of_lt_left _ h₁
    rwa [sub_sub_cancel] at this
  have he0 : e ≠ 0 := fun h0 =>
    hz0 ((Valuation.zero_iff _).mp (by rw [← hve, h0, Valuation.map_zero]))
  refine ⟨e⁻¹, E.inv_mem he, ?_⟩
  have hpos : 0 < V.valuation (z * e) := (Valuation.pos_iff _).mpr (mul_ne_zero hz0 he0)
  refine (mul_lt_mul_iff_right₀ hpos).mp ?_
  have hR : V.valuation (z * e * y) = V.valuation (z * z * y) := by
    simp only [map_mul, hve]
  rw [← map_mul V.valuation (z * e) (z⁻¹ - e⁻¹), ← map_mul V.valuation (z * e) y, hR,
    show z * e * (z⁻¹ - e⁻¹) = e * (z * z⁻¹) - z * (e * e⁻¹) by ring, mul_inv_cancel₀ hz0,
    mul_inv_cancel₀ he0, mul_one, mul_one, Valuation.map_sub_swap]
  exact h₂

end IsApproximatedBy

variable (V) in
/-- **The closure of a subfield** (Volume 9, Section 8.2 of the handbook). The elements of `K` in the closure of `E` for `V` form a subfield of `K`. -/
def approxSubfield (E : Subfield K) : Subfield K where
  carrier := {z | IsApproximatedBy V E z}
  zero_mem' := IsApproximatedBy.of_mem E.zero_mem
  one_mem' := IsApproximatedBy.of_mem E.one_mem
  add_mem' := fun hz hw => IsApproximatedBy.add hz hw
  neg_mem' := fun hz => IsApproximatedBy.neg hz
  mul_mem' := fun hz hw => IsApproximatedBy.mul hz hw
  inv_mem' := fun _ hz => IsApproximatedBy.inv hz

theorem mem_approxSubfield : z ∈ approxSubfield V E ↔ IsApproximatedBy V E z := Iff.rfl

section Intermediate

variable {k : Type*} [Field k] [Algebra k K]

/-- **The closure contains `E(t)`.** Let `E` be an intermediate field of `K/k`, and let `t` be in the closure of `E`. Then each element of `E(t) = k(E ∪ {t})` is in the closure of `E`. -/
theorem isApproximatedBy_of_mem_adjoin {E : IntermediateField k K} {t : K}
    (ht : IsApproximatedBy V E.toSubfield t)
    (hz : z ∈ IntermediateField.adjoin k (insert t (E : Set K))) :
    IsApproximatedBy V E.toSubfield z := by
  set C : IntermediateField k K := (approxSubfield V E.toSubfield).toIntermediateField
    fun c => IsApproximatedBy.of_mem (E.algebraMap_mem c)
  have hle : IntermediateField.adjoin k (insert t (E : Set K)) ≤ C := by
    rw [IntermediateField.adjoin_le_iff]
    exact Set.insert_subset ht fun x hx => IsApproximatedBy.of_mem hx
  exact hle hz

end Intermediate

end Closure

section Step

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {V : ValuationSubring K}

/-- **The witness of one step** (Volume 9, Definition 14.9.3, part 1, of the handbook). The element `t ∈ K` is transcendental over the intermediate field `E`, and `t` is a limit of a pseudo Cauchy sequence in `E` of transcendental type or `t` is in the closure of `E`. In rank one each pseudo Cauchy sequence has a cofinal subsequence indexed by `ℕ` (`isStepOverSubfield_of_family`). -/
structure IsStepOverSubfield (V : ValuationSubring K) (E : IntermediateField k K) (t : K) : Prop where
  /-- The element `t` is transcendental over `E`. -/
  transcendental : Transcendental E t
  /-- The element `t` is a limit of a pseudo Cauchy sequence in `E` of transcendental type, or it is in the closure of `E`. -/
  limit_or_mem_closure :
    (∃ c : ℕ → E, IsTranscendentalPseudoLimit V c t) ∨ IsApproximatedBy V E.toSubfield t

/-- **A pseudo Cauchy family gives a witness in rank one** (Volume 9, Lemma 3.58.4, part 3, and Lemma 10.3.8 of the handbook). Let `V` have rank one, and let `t` be a limit of a pseudo Cauchy family in `E` of transcendental type, indexed by a totally ordered set with no largest element. Then `t` is a witness of one step over `E`. -/
theorem isStepOverSubfield_of_family {Λ : Type*} [LinearOrder Λ] [NoMaxOrder Λ]
    (hdim : ringKrullDim V = 1) {E : IntermediateField k K} {t : K} {c : Λ → E}
    (hcs : IsPseudoCauchyFamily V (fun ρ => algebraMap E K (c ρ)))
    (hlim : IsPseudoLimitFamily V (fun ρ => algebraMap E K (c ρ)) t)
    (htt : IsTranscendentalTypeFamily V c) : IsStepOverSubfield V E t := by
  have := T5Bridge.mulArchimedean_valueGroup hdim
  obtain ⟨e, -, -, h⟩ := T9Family.exists_isTranscendentalPseudoLimit hcs hlim htt
  exact ⟨h.transcendental, Or.inl ⟨_, h⟩⟩

/-- **The dense step, inside `K`** (Volume 9, Proposition 3.45.10 of the handbook, for one variable, and Remark 3.58.8). Let `E` be an intermediate field of `K/k`, and let `t ∈ K` be transcendental over `E` and in the closure of `E`. If `E` has the property M for the restriction of `V`, then `E(t) = k(E ∪ {t})` has the property M for the restriction of `V`. -/
theorem hasPropertyM_adjoin_insert_of_mem_closure {E : IntermediateField k K} {t : K}
    (ht : Transcendental E t) (hcl : IsApproximatedBy V E.toSubfield t)
    (hM : HasPropertyM k (V.comap (algebraMap E K))) :
    HasPropertyM k (V.comap (algebraMap (IntermediateField.adjoin k (insert t (E : Set K))) K)) := by
  set F' := IntermediateField.adjoin k (insert t (E : Set K)) with hF'
  have hle : E ≤ F' := fun z hz => IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ hz)
  have htF' : t ∈ F' := IntermediateField.subset_adjoin k _ (Set.mem_insert _ _)
  let _ : Algebra E F' := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower k E F' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower E F' K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  set t' : F' := ⟨t, htF'⟩
  have ht' : Transcendental E t' :=
    (transcendental_algebraMap_iff (A := K) (algebraMap F' K).injective).mp ht
  -- Each element of `F'` is a quotient of two polynomials in `t'` over `E`.
  have hgen : ∀ z : F', ∃ p q : E[X], z = aeval t' p / aeval t' q := by
    intro z
    have hz : (z : K) ∈ IntermediateField.adjoin E {t} := by
      have hsub : ∀ x : K, x ∈ F' → x ∈ IntermediateField.adjoin E {t} := by
        intro x hx
        rw [hF', T9Tower.adjoin_insert_eq] at hx
        exact hx
      exact hsub _ z.2
    obtain ⟨p, q, hpq⟩ := (IntermediateField.mem_adjoin_simple_iff E (z : K)).mp hz
    refine ⟨p, q, Subtype.ext ?_⟩
    rw [hpq, IntermediateField.coe_div]
    congr 1
    · exact aeval_algebraMap_apply K t' p
    · exact aeval_algebraMap_apply K t' q
  -- The field `E` is dense in `F'`, because `F'` lies in the closure of `E`.
  have hden : DenseSubfield (V.comap (algebraMap F' K)).valuation
      (algebraMap E F').fieldRange := by
    intro z y hy
    have hy' : (y : K) ≠ 0 := fun h => hy (Subtype.ext h)
    obtain ⟨c, hc, hlt⟩ := isApproximatedBy_of_mem_adjoin hcl z.2 (y : K) hy'
    refine ⟨algebraMap E F' ⟨c, hc⟩, ⟨⟨c, hc⟩, rfl⟩, ?_⟩
    rw [T1DescentAssembly.valuation_lt_iff_of_comap_eq rfl, map_sub]
    exact hlt
  have hW : (V.comap (algebraMap F' K)).comap (algebraMap E F') = V.comap (algebraMap E K) := by
    rw [ValuationSubring.comap_comap]
    rfl
  exact CompletionPrinciple.hasPropertyM_of_transcendental (k := k) ht' hgen hden
    (by rw [hW]; exact hM)

/-- **M goes from `E` to `E(t)`** (Volume 9, Theorem 3.58.7 and Proposition 3.45.10 of the handbook). Let `t` be a witness of one step over `E`. If `E` has the property M, then `E(t) = k(E ∪ {t})` has the property M. -/
theorem hasPropertyM_adjoin_insert_of_step {E : IntermediateField k K} {t : K}
    (h : IsStepOverSubfield V E t) (hM : HasPropertyM k (V.comap (algebraMap E K))) :
    HasPropertyM k (V.comap (algebraMap (IntermediateField.adjoin k (insert t (E : Set K))) K)) := by
  rcases h.limit_or_mem_closure with ⟨c, hc⟩ | hcl
  · exact T9Tower.hasPropertyM_adjoin_insert hc hM
  · exact hasPropertyM_adjoin_insert_of_mem_closure h.transcendental hcl hM

/-- **The step is immediate** (Volume 9, Lemma 14.9.4, part 2, first step, of the handbook). Let `t` be a witness of one step over `E`. Then `E(t) = k(E ∪ {t})` is immediate over `E`. -/
theorem isImmediateWithin_adjoin_insert_of_step {E : IntermediateField k K} {t : K}
    (h : IsStepOverSubfield V E t) :
    IsImmediateWithin V (E : Set K)
      (IntermediateField.adjoin k (insert t (E : Set K)) : Set K) := by
  rcases h.limit_or_mem_closure with ⟨c, hc⟩ | hcl
  · exact T9Tower.isImmediateWithin_adjoin_insert hc
  · intro z hz hz0
    exact isApproximatedBy_of_mem_adjoin hcl hz z hz0

end Step

section Glue

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {Ω : Type*} [Field Ω] [IsAlgClosed Ω]
  [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
  {V : ValuationSubring K} {W : ValuationSubring Ω}

/-- **The glue lemma for one step over dimension three** (Volume 9, Lemma 14.9.4, part 1, of the handbook). Let `K` be a function field over `k`, let `Ω` be an algebraically closed field algebraic over `K`, and let `V = W ∩ K` have rank one. Let `E` be an intermediate field of `K/k`, and let `t` be a witness of one step over `E`: `t` is transcendental over `E`, and `t` is a limit of a pseudo Cauchy sequence in `E` of transcendental type or is in the closure of `E`. Let `K` lie in the henselization of `E(t) = k(E ∪ {t})` in `Ω`. If `E` has the property M (`hM`), then `K` has the property M, and `V` has local uniformization.

In the handbook `E` has transcendence degree 3, and Theorem 3.48.7 gives `hM`. Theorem 3.48.7 is not in Lean, so `hM` is a hypothesis. -/
theorem hasPropertyM_and_hasLocalUniformization (hVW : W.comap (algebraMap K Ω) = V)
    (hdim : ringKrullDim V = 1) (hK : IsFunctionField k K) {E : IntermediateField k K} {t : K}
    (hstep : IsStepOverSubfield V E t)
    (hle : (IsScalarTower.toAlgHom k K Ω).fieldRange ≤ henselization W.valuation
      ((IntermediateField.adjoin k (insert t (E : Set K))).map (IsScalarTower.toAlgHom k K Ω)))
    (hM : HasPropertyM k (V.comap (algebraMap E K))) :
    HasPropertyM k V ∧ HasLocalUniformization k V :=
  T9Tower.hasPropertyM_of_le_henselization hVW hdim hK hle
    (hasPropertyM_adjoin_insert_of_step hstep hM)

/-- **The glue lemma, part 2** (Volume 9, Lemma 14.9.4, part 2, of the handbook). With the hypotheses of `hasPropertyM_and_hasLocalUniformization` but without `hM`, `K` is immediate over `E`: each nonzero `z ∈ K` has `a ∈ E` with `v(z - a) < v(z)`. So `E` has the value group and the residue field of `K`. -/
theorem isImmediateWithin_univ (hVW : W.comap (algebraMap K Ω) = V) (hdim : ringKrullDim V = 1)
    (hK : IsFunctionField k K) {E : IntermediateField k K} {t : K}
    (hstep : IsStepOverSubfield V E t)
    (hle : (IsScalarTower.toAlgHom k K Ω).fieldRange ≤ henselization W.valuation
      ((IntermediateField.adjoin k (insert t (E : Set K))).map (IsScalarTower.toAlgHom k K Ω))) :
    IsImmediateWithin V (E : Set K) Set.univ := by
  obtain ⟨-, -, hden⟩ := T2Assembly.finite_separable_dense_of_le_henselization hVW hK hle
    (fun z y hz hy => exists_valuation_sub_lt_of_mem_henselization W
      (fun e y he hy => exists_valuation_pow_lt_of_comap_eq hVW hdim he hy) _ hz hy)
  refine (isImmediateWithin_adjoin_insert_of_step hstep).trans fun z _ hz0 => ?_
  obtain ⟨c, hc, h, -⟩ := hden.exists_valuation_sub_lt hz0
  exact ⟨c, hc, h⟩

end Glue

section KernelThree

/-- **One step over dimension three** (Volume 9, Definition 14.9.3 of the handbook, the class `D₃`). There are an intermediate field `E` of `K/k` with `trdeg_k E = 3` and a witness `t` of one step over `E` (`IsStepOverSubfield`), and an extension `W` of `V` to the algebraic closure of `K`, such that `K` lies in the henselization of `E(t) = k(E ∪ {t})` for `W`. The handbook also asks that `V` has rank one and `trdeg_k K = 4`. In the kernel K3 these are hypotheses of the cell. -/
def IsOneStepOverDimThree (k : Type u) {K : Type u} [Field k] [Field K] [Algebra k K]
    (V : ValuationSubring K) : Prop :=
  ∃ (E : IntermediateField k K) (t : K), Algebra.trdeg k E = 3 ∧ IsStepOverSubfield V E t ∧
    ∃ W : ValuationSubring (AlgebraicClosure K), W.comap (algebraMap K (AlgebraicClosure K)) = V ∧
      (IsScalarTower.toAlgHom k K (AlgebraicClosure K)).fieldRange ≤ henselization W.valuation
        ((IntermediateField.adjoin k (insert t (E : Set K))).map
          (IsScalarTower.toAlgHom k K (AlgebraicClosure K)))

/-- **The property M in transcendence degree 3, for a subfield** (Volume 9, Theorem 3.48.7 of the handbook, with Definition 3.45.1, part 3): let `K` be a function field over a field `k`, let `V` be a valuation of `K/k`, and let `E` be an intermediate field of `K/k` with `trdeg_k E = 3`. Then `E` has the property M for the restriction of `V`.

Source: Theorem 3.48.7 of the handbook, a result of this project with the cited input [CP19, Theorem 1.1] and [CJS20, Corollary 0.4]. Status: not in Lean. It is a definition of a proposition, not an axiom. -/
def PropertyMTrdegThreeSubfield : Prop :=
  ∀ (k K : Type u) [Field k] [Field K] [Algebra k K], IsFunctionField k K →
    ∀ (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K] (E : IntermediateField k K),
      Algebra.trdeg k E = 3 → HasPropertyM k (V.comap (algebraMap E K))

/-- **The class `D₃` of the kernel K3** (Volume 9, Lemma 14.9.4, part 3, of the handbook): the statement `Singularity.LocalUniformizationNotCompleteCell p r s` for the valuations in the class `D₃` (`IsOneStepOverDimThree`). It is a definition of a proposition, not an axiom. `localUniformizationNotCompleteCellOneStep_of_propertyM` proves it from Theorem 3.48.7. -/
def LocalUniformizationNotCompleteCellOneStep (p r s : ℕ) : Prop :=
  ∀ (k K : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K],
    IsFunctionField k K → Algebra.trdeg k K = (r + s : ℕ) →
      ∀ (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K],
        ringKrullDim V = 1 → residueTrdeg k V = 0 → rationalRank V = r →
          ¬ IsCompleteCase k V → IsOneStepOverDimThree k V → HasLocalUniformization k V

/-- **Local uniformization for the class `D₃` of the kernel K3** (Volume 9, Lemma 14.9.4, part 3, of the handbook). Theorem 3.48.7 for the subfields (`PropertyMTrdegThreeSubfield`) gives local uniformization for each valuation of the kernel K3 in the class `D₃`, for each `p`, `r` and `s`. This does not prove the kernel K3: the valuations of K3 outside the class `D₃` are open. -/
theorem localUniformizationNotCompleteCellOneStep_of_propertyM
    (hM3 : PropertyMTrdegThreeSubfield.{u}) (p r s : ℕ) :
    LocalUniformizationNotCompleteCellOneStep.{u} p r s := by
  intro k K _ _ _ _ _ hK _ V _ _ hdim _ _ _ hD
  obtain ⟨E, t, hE, hstep, W, hVW, hle⟩ := hD
  exact (hasPropertyM_and_hasLocalUniformization hVW hdim hK hstep hle (hM3 k K hK V E hE)).2

end KernelThree

end T0KernelThreeStep

end Singularity
