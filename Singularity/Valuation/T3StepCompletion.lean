/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3RationalSetting
import Singularity.Valuation.T3ClosureAction
import Singularity.Valuation.T3IndexChain

/-!
# The data of Theorem 7.4.9, part 1, for the field `E_0`

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box D12 of the plan for (UP_m) when the value group is not finitely generated. It closes a part of gap G6 of the design note D12-assembly-plan.md. In link L9 of the note A11, Theorem 6.7.4 (box D8) gives HR(`E_0`) for the field `E_0 = K^p(c_1, ..., c_m)`. Then Theorem 7.4.9, part 1, of Volume 9 (`T3RationalDense.hasRationalHenselianSubfield_iff_isRationalCompleteField`) turns HR(`E_0`) into the rationality of the closure `E'` of `E_0` in the rational complete field `G`. That theorem needs the setting `IsT2Setting` for `E_0` and the data of a completion `E'` of `E_0`. This file gives these data.

## Main definitions

* `closureField v E`: the closure `E'` of an intermediate field `E` of `G`, as an intermediate field of `G` over `k`.

## Main results

* `isSequentiallyComplete_closureField`: if `G` is complete, then `E'` is complete.
* `denseSubfield_closureField`: `E` is dense in `E'`.
* `hasRationalValues_of_pow_mem`: if `G` has the values of the Setting and `G^p ⊆ E`, then `E` has them with the same rational rank `m`.
* `isAnalyticRegime_of_pow_mem`: if `[G : G^p] = p^{m+1}` and `G^p ⊆ E`, then `[E : E^p] = p^{m+1}` (Lemma 6.2.1).
* `isT2Setting_of_dense`: a dense subfield of transcendence degree `m + 1` of a field with the values of the Setting is in the setting `IsT2Setting` (Lemma 7.4.1, parts 1 and 2).
* `hasRationalHenselianSubfield_iff_of_dense`: Theorem 7.4.9, part 1, for a dense subfield `E` of a complete field `F`. HR(`E`) holds if and only if `F` is a rational complete field of rational rank `m`.
* `hasRationalHenselianSubfield_iff_closureField`: the same for `E_0 ⊆ E'` with `G^p ⊆ E_0` in a rational complete field `G`. This is the form that link L9 uses.

## The proof

The closure `E'` of `E` is the set of the elements that `E` approximates (`T3ClosureAction.approxClosure`). It is complete (`T3ClosureAction.isSequentiallyComplete_approxClosure`) and `E` is dense in it by the definition. The values of `G` give the values of `E` through the `p`-th powers: `v(x^p) = v(x)^p`, so the elements `s_i^p` have free values, and each value of `E` has a power in the group of the `v(s_i^p)`. The `p`-degree is the `p`-degree of `G` by the chain of Proposition R4.8 (`T3IndexChain.exists_chain_of_isAnalyticRegime`). The rest is `T3RationalSetting.isT2Data_of_dense` and Theorem 7.4.9, part 1.

## The scope

* The function field condition and the transcendence degree `m + 1` of `E_0` are hypotheses of `hasRationalHenselianSubfield_iff_closureField`. They depend on the choice of `E_0` in link L2.
* The results use no quoted literature and no named hypothesis. `#print axioms` of the main results shows only `propext`, `Classical.choice` and `Quot.sound`.

## References

* The handbook, Volume 9, Section 7.4: Lemma 7.4.1, Theorem 7.4.9, part 1 (Lemma 6.11.1 and Theorem 6.11.8, part 1, of Chapter 6), and Section 6.2: Lemma 6.2.1.
* The research notes on Target T3: A11 (link L9) and D12-assembly-plan.md (gap G6).
-/

open scoped NNReal

open IntermediateField Module

namespace Singularity

namespace T3StepCompletion

open T1DescentAssembly T2Assembly T3Assembly T3StepCriterion T3InseparableBase T3RationalComplete
  T3RationalSetting T3ActionClosure T3ClosureAction

section Closure

variable {k G : Type*} [Field k] [Field G] [Algebra k G] (v : Valuation G ℝ≥0)

/-- **The closure `E'` of `E` in `G`.** The elements of `G` that `E` approximates, as an intermediate field of `G` over `k`. -/
noncomputable def closureField (E : IntermediateField k G) : IntermediateField k G :=
  (approxClosure v E.toSubfield).toIntermediateField fun c =>
    le_approxClosure v E.toSubfield (E.algebraMap_mem c)

variable {v}

theorem le_closureField (E : IntermediateField k G) : E ≤ closureField v E :=
  fun _ hx => le_approxClosure v E.toSubfield hx

/-- **The closure is complete.** -/
theorem isSequentiallyComplete_closureField (hv : IsSequentiallyComplete v)
    (E : IntermediateField k G) :
    IsSequentiallyComplete (v.comap (algebraMap (closureField v E) G)) :=
  isSequentiallyComplete_approxClosure v hv E.toSubfield

/-- **`E` is dense in its closure.** -/
theorem denseSubfield_closureField (E : IntermediateField k G) :
    DenseSubfield (v.comap (algebraMap (closureField v E) G))
      (IntermediateField.restrict (le_closureField (v := v) E)).toSubfield := by
  intro z y hy
  have hy' : 0 < v (y : G) := by
    rw [pos_iff_ne_zero, Ne, Valuation.zero_iff]
    exact fun h => hy (Subtype.ext h)
  obtain ⟨y₀, hy₀, hlt⟩ := (z.2 : IsApprox v (E.toSubfield : Set G) (z : G)) _ hy'
  refine ⟨⟨y₀, le_closureField E hy₀⟩, (IntermediateField.mem_restrict _ _).2 hy₀, ?_⟩
  exact hlt

end Closure

section Values

variable {k G : Type*} [Field k] [Field G] [Algebra k G] {v : Valuation G ℝ≥0} {p m : ℕ}

theorem eq_one_of_pow_eq_one {x : ℝ≥0} {n : ℕ} (hn : n ≠ 0) (h : x ^ n = 1) : x = 1 := by
  rcases lt_trichotomy x 1 with hx | hx | hx
  · exact absurd h (pow_lt_one₀ zero_le hx hn).ne
  · exact hx
  · exact absurd h (one_lt_pow₀ hx hn).ne'

/-- **The values of the Setting pass to a field that contains `G^p`.** If `G` has the values of the Setting of rational rank `m` and `G^p ⊆ E`, then `E` has them, with the elements `s_i^p`. -/
theorem hasRationalValues_of_pow_mem (hp : p ≠ 0) (hv : HasRationalValues k v m)
    {E : IntermediateField k G} (hE : ∀ x : G, x ^ p ∈ E) :
    HasRationalValues k (v.comap (algebraMap E G)) m := by
  obtain ⟨h1, ⟨x, hx0, hx1⟩, hres, s, hs0, hfree, hpow⟩ := hv
  refine ⟨fun c hc => h1 c hc, ⟨⟨x ^ p, hE x⟩, ?_, ?_⟩, fun y hy => ?_,
    fun i => ⟨s i ^ p, hE (s i)⟩, fun i => ?_, fun a ha => ?_, fun y hy => ?_⟩
  · change v (x ^ p) ≠ 0
    rw [map_pow]
    exact pow_ne_zero _ hx0
  · change v (x ^ p) ≠ 1
    rw [map_pow]
    exact fun h => hx1 (eq_one_of_pow_eq_one hp h)
  · obtain ⟨c, hc⟩ := hres y hy
    exact ⟨c, hc⟩
  · change v (s i ^ p) ≠ 0
    rw [map_pow]
    exact pow_ne_zero _ (hs0 i)
  · change ∏ i, v (s i ^ p) ^ a i = 1 at ha
    apply hfree
    apply eq_one_of_pow_eq_one hp
    rw [← ha, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
  · have hy' : (y : G) ≠ 0 := fun h => hy (Subtype.ext h)
    obtain ⟨n, hn, a, ha⟩ := hpow y hy'
    refine ⟨n * p, Nat.mul_pos hn (Nat.pos_of_ne_zero hp), a, ?_⟩
    change v (y : G) ^ (n * p) = ∏ i, v (s i ^ p) ^ a i
    rw [pow_mul, ha, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]

/-- **The `p`-degree of a field that contains `G^p`** (Volume 9, Lemma 6.2.1). If `[G : G^p] = p^{m+1}` and `G^p ⊆ E`, then `[E : E^p] = p^{m+1}`. -/
theorem isAnalyticRegime_of_pow_mem [hp : Fact p.Prime] [CharP G p]
    (hG : IsAnalyticRegime G p m) {E : IntermediateField k G} (hE : ∀ x : G, x ^ p ∈ E) :
    IsAnalyticRegime E p m := by
  have hle : pthPowers G p ≤ E.toSubfield := by
    rw [pthPowers, Subfield.closure_le]
    rintro _ ⟨x, rfl⟩
    exact hE x
  obtain ⟨r, K, -, hKr, -, -, hK, -⟩ := T3IndexChain.exists_chain_of_isAnalyticRegime hG _ hle
  have h := (hK r le_rfl).2
  rw [hKr] at h
  exact h

end Values

section Setting

universe u

variable {p m : ℕ} [hp : Fact p.Prime] {k F Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p]
  [Field F] [Algebra k F] {v : Valuation F ℝ≥0} {E : IntermediateField k F}
  {V : ValuationSubring E} [Algebra k V] [IsScalarTower k V E]
  [Field Ω] [Algebra E Ω] [Algebra k Ω] [IsScalarTower k E Ω] {W : ValuationSubring Ω}

omit [IsAlgClosed k] [CharP k p] [Algebra k Ω] [IsScalarTower k E Ω] in
/-- **A dense subfield is in the Setting** (Volume 9, Lemma 7.4.1, parts 1 and 2, Lemma 6.11.1 of Chapter 6). Let `F` have the values of the Setting of rational rank `m`, and let `E` be a dense subfield of `F` that is a function field of transcendence degree `m + 1` over `k`, with a valuation subring `V` equivalent to the restriction of `v`. Then `(E, V)` and each `W` over `V` are in the setting `IsT2Setting`. -/
theorem isT2Setting_of_dense (hv : HasRationalValues k v m) (hE : DenseSubfield v E.toSubfield)
    (hV : (v.comap (algebraMap E F)).IsEquiv V.valuation) (hfun : IsFunctionField k E)
    (htr : Algebra.trdeg k E = (m + 1 : ℕ)) (hW : W.comap (algebraMap E Ω) = V) :
    IsT2Setting m k E Ω V W :=
  ⟨isT2Data_of_dense hv hE hV hfun htr, hW⟩

/-- **Theorem 7.4.9, part 1, for a dense subfield** (Volume 9, Theorem 7.4.9, part 1, Theorem 6.11.8, part 1, of Chapter 6). Let `F` be complete, with the values of the Setting of rational rank `m` and `[F : F^p] = p^{m+1}`, and let `E` be a dense subfield of `F` that is a function field of transcendence degree `m + 1` over `k`, with a valuation subring `V` equivalent to the restriction of `v`. Let `Ω` be an algebraic closure of `E` with `W` over `V`. Then HR(`E`) holds if and only if `F` is a rational complete field of rational rank `m`. -/
theorem hasRationalHenselianSubfield_iff_of_dense [IsAlgClosed Ω] [Algebra.IsAlgebraic E Ω]
    (hv : HasRationalValues k v m) (hE : DenseSubfield v E.toSubfield)
    (hV : (v.comap (algebraMap E F)).IsEquiv V.valuation) (hfun : IsFunctionField k E)
    (htr : Algebra.trdeg k E = (m + 1 : ℕ)) (hW : W.comap (algebraMap E Ω) = V)
    (hcomp : IsSequentiallyComplete v) (hdeg : IsAnalyticRegime F p m) :
    HasRationalHenselianSubfield m k E V W ↔ IsRationalCompleteField k v m :=
  T3RationalDense.hasRationalHenselianSubfield_iff_isRationalCompleteField
    (isT2Setting_of_dense hv hE hV hfun htr hW) hV hcomp
    (fun z y hy => by
      obtain ⟨c, hc, hzc⟩ := hE z y hy
      exact ⟨c, ⟨⟨c, hc⟩, rfl⟩, hzc⟩) hdeg

omit [IsAlgClosed k] [CharP k p] [Algebra k V] [IsScalarTower k V E] [Algebra k Ω]
  [IsScalarTower k E Ω] in
/-- **The field `Ω` and the valuation subring `W`.** An algebraic closure of `E` has a valuation subring over `V`. -/
theorem exists_comap_eq_algebraicClosure (V : ValuationSubring E) :
    ∃ W : ValuationSubring (AlgebraicClosure E), W.comap (algebraMap E (AlgebraicClosure E)) = V :=
  Singularity.ValuationSubring.exists_comap_eq V

end Setting

section Step

universe u

variable {p m : ℕ} [hp : Fact p.Prime] {k G Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p]
  [Field G] [Algebra k G] [CharP G p] {v : Valuation G ℝ≥0} {E₀ : IntermediateField k G}

/-- **Theorem 7.4.9, part 1, for `E_0` and its closure** (link L9 of the note A11). Let `G` be a complete rational complete field of rational rank `m` with `[G : G^p] = p^{m+1}`, and let `E_0` be an intermediate field with `G^p ⊆ E_0`. Let `E'` be the closure of `E_0`, and let `E_0` (as a subfield of `E'`) be a function field of transcendence degree `m + 1` over `k`, with a valuation subring `V` equivalent to the restriction of `v`. Then HR(`E_0`) holds if and only if `E'` is a rational complete field of rational rank `m`. -/
theorem hasRationalHenselianSubfield_iff_closureField
    (hG : IsRationalCompleteField k v m) (hcomp : IsSequentiallyComplete v)
    (hdeg : IsAnalyticRegime G p m) (hE : ∀ x : G, x ^ p ∈ E₀)
    {V : ValuationSubring (IntermediateField.restrict (le_closureField (v := v) E₀))}
    [Algebra k V] [IsScalarTower k V (IntermediateField.restrict (le_closureField (v := v) E₀))]
    (hV : ((v.comap (algebraMap (closureField v E₀) G)).comap
      (algebraMap (IntermediateField.restrict (le_closureField (v := v) E₀))
        (closureField v E₀))).IsEquiv V.valuation)
    (hfun : IsFunctionField k (IntermediateField.restrict (le_closureField (v := v) E₀)))
    (htr : Algebra.trdeg k (IntermediateField.restrict (le_closureField (v := v) E₀)) =
      (m + 1 : ℕ))
    [Field Ω] [Algebra (IntermediateField.restrict (le_closureField (v := v) E₀)) Ω]
    [Algebra k Ω] [IsScalarTower k (IntermediateField.restrict (le_closureField (v := v) E₀)) Ω]
    [IsAlgClosed Ω] [Algebra.IsAlgebraic (IntermediateField.restrict (le_closureField (v := v) E₀)) Ω]
    {W : ValuationSubring Ω}
    (hW : W.comap (algebraMap (IntermediateField.restrict (le_closureField (v := v) E₀)) Ω) = V) :
    HasRationalHenselianSubfield m k (IntermediateField.restrict (le_closureField (v := v) E₀))
        V W ↔
      IsRationalCompleteField k (v.comap (algebraMap (closureField v E₀) G)) m := by
  have hE' : ∀ x : G, x ^ p ∈ closureField v E₀ := fun x => le_closureField E₀ (hE x)
  exact hasRationalHenselianSubfield_iff_of_dense
    (hasRationalValues_of_pow_mem hp.out.ne_zero (hasRationalValues_of_isRationalCompleteField hG)
      hE')
    (denseSubfield_closureField E₀) hV hfun htr hW (isSequentiallyComplete_closureField hcomp E₀)
    (isAnalyticRegime_of_pow_mem hdeg hE')

end Step

end T3StepCompletion

end Singularity
