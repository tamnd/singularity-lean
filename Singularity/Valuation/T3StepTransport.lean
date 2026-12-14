/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3StepCompletion

/-!
# From HR(`E_0`) in `K` to the rationality of the closure `E'` in `G`

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box D12 of the plan for (UP_m) when the value group is not finitely generated. It closes the first assembly item after gap G6 of the design note D12-assembly-plan.md. In link L9 of the note A11, Theorem 6.7.4 (box D8, `Singularity.GoodRingStepStatement`) gives HR(`F`) for an intermediate field `F` of `K/k`, where `K = k(ζ)` is a subfield of the complete field `G`. Theorem 7.4.9, part 1, in the form `T3StepCompletion.hasRationalHenselianSubfield_iff_closureField` asks for HR of the image `E_0` of `F` as a subfield of its closure `E'` in `G`. This file moves HR from the one form to the other, and gives the rationality of `E'`.

## Main results

* `hasRationalHenselianSubfield_of_algEquiv`: HR passes along an isomorphism over `k` that keeps the maps to `Ω` and the valuation subrings.
* `toSubfield_closureField`: if `v` is not trivial, then the closure `E'` of `T3StepCompletion` is the field `approxSubfield v E` of `T3StepCriterion`, the form of link L1 (`T3PolynomialLineTransport.exists_polynomial_line_of_finrank_eq`).
* `closureField_eq_of_toSubfield_eq`, `isRationalCompleteField_of_toSubfield_eq`: the closure is each intermediate field with the same elements as `approxSubfield v E`, and the rationality passes to it.
* `stepEquiv`: the isomorphism over `k` from `F` to the image `E_0` of `F` in `E'`.
* `isRationalCompleteField_closureField_of_hasRationalHenselianSubfield`: link L9. HR(`F`) for the restriction of a valuation subring `V` of `K` gives that `E'` is a rational complete field of rational rank `m`.

## The proof

The map `σ : F → E_0` is `a ↦ a` (`IntermediateField.equivMap` and `IntermediateField.restrictAlgEquiv`). The field `Ω` of `F` becomes a field over `E_0` by `σ⁻¹`, so the maps to `Ω` agree. The valuation subring of `E_0` is the valuation subring of the restriction of `v`, and `σ` maps the restriction of `V` onto it, because `V` is equivalent to the restriction of `v`. So the elements `x_i, t` of HR(`F`) give elements `σ(x_i), σ(t)` of HR(`E_0`). The function field condition and the transcendence degree pass along `σ` (`AlgEquiv.trdeg_eq`).

## The scope

* The function field condition and the transcendence degree `m + 1` of `F` are hypotheses here. `T3StepFunctionField` gives them from the data of the step.
* The results use no quoted literature and no named hypothesis. `#print axioms` of the main results shows only `propext`, `Classical.choice` and `Quot.sound`.

## References

* The handbook, Volume 9, Section 7.4: Theorem 7.4.9, part 1 (Theorem 6.11.8, part 1, of Chapter 6); Section 6.7: Theorem 6.7.4; Proposition 3.50.7, part 3 (HR).
* The research notes on Target T3: A11 (links L1 and L9) and D12-assembly-plan.md (gap G6 and section 6).
-/

open scoped NNReal

open IntermediateField

namespace Singularity

namespace T3StepTransport

open T1DescentAssembly T2Assembly T3Assembly T3StepCriterion T3RationalComplete T3RationalSetting
  T3ActionClosure T3StepCompletion

/-! ### HR along an isomorphism -/

section HR

/-- An element has the value 1 for a valuation subring exactly when it is not zero and it and its inverse are in the ring. -/
theorem valuation_eq_one_iff {K : Type*} [Field K] (V : ValuationSubring K) {y : K} :
    V.valuation y = 1 ↔ y ≠ 0 ∧ y ∈ V ∧ y⁻¹ ∈ V := by
  constructor
  · intro h
    have hy : y ≠ 0 := fun h0 => by
      rw [h0, map_zero] at h
      exact zero_ne_one h
    refine ⟨hy, (V.valuation_le_one_iff y).1 h.le, (V.valuation_le_one_iff _).1 ?_⟩
    rw [map_inv₀, h, inv_one]
  · rintro ⟨hy, h1, h2⟩
    refine le_antisymm ((V.valuation_le_one_iff y).2 h1) ?_
    simpa using (V.valuation.val_le_one_iff (inv_ne_zero hy)).1 ((V.valuation_le_one_iff _).2 h2)

variable {r : ℕ} {k A B Ω : Type*} [Field k] [Field A] [Field B] [Algebra k A] [Algebra k B]
  [Field Ω] [Algebra A Ω] [Algebra B Ω] [Algebra k Ω] [IsScalarTower k A Ω] [IsScalarTower k B Ω]

/-- **HR along an isomorphism.** Let `σ : A → B` be an isomorphism over `k` that keeps the maps to `Ω`, and let it map the valuation subring `V_A` onto `V_B`. Then HR(`A`) gives HR(`B`), with the elements `σ(x_i)` and `σ(t)`. -/
theorem hasRationalHenselianSubfield_of_algEquiv (σ : A ≃ₐ[k] B)
    (hΩ : ∀ a, algebraMap B Ω (σ a) = algebraMap A Ω a) {VA : ValuationSubring A}
    {VB : ValuationSubring B} (hV : ∀ a, σ a ∈ VB ↔ a ∈ VA) {W : ValuationSubring Ω}
    (h : HasRationalHenselianSubfield r k A VA W) : HasRationalHenselianSubfield r k B VB W := by
  obtain ⟨x, t, hx0, hfree, hle⟩ := h
  have hval : ∀ a : A, VB.valuation (σ a) = 1 ↔ VA.valuation a = 1 := fun a => by
    rw [valuation_eq_one_iff, valuation_eq_one_iff, ← map_inv₀, hV, hV, Ne, Ne,
      map_eq_zero_iff σ σ.injective]
  refine ⟨fun i => σ (x i), σ t, fun i => (map_ne_zero σ).2 (hx0 i), fun a ha => hfree a ?_, ?_⟩
  · have e : laurentMonomial (fun i => σ (x i)) a = σ (laurentMonomial x a) := by
      simp [laurentMonomial, map_prod, map_zpow₀]
    rwa [e, hval] at ha
  · set fA := IsScalarTower.toAlgHom k A Ω
    set fB := IsScalarTower.toAlgHom k B Ω
    have hcomp : fB.comp (σ : A →ₐ[k] B) = fA := AlgHom.ext hΩ
    have hS : insert (σ t) (Set.range fun i => σ (x i)) =
        (σ : A →ₐ[k] B) '' insert t (Set.range x) := by
      rw [Set.image_insert_eq, ← Set.range_comp]
      rfl
    rw [hS, ← adjoin_map, map_map, hcomp]
    refine le_trans ?_ hle
    rintro _ ⟨b, rfl⟩
    refine ⟨σ.symm b, ?_⟩
    change algebraMap A Ω (σ.symm b) = algebraMap B Ω b
    rw [← hΩ, σ.apply_symm_apply]

/-- **A function field along an isomorphism.** -/
theorem isFunctionField_of_algEquiv (σ : A ≃ₐ[k] B) (h : IsFunctionField k A) :
    IsFunctionField k B := by
  classical
  obtain ⟨s, hs⟩ := h
  refine ⟨s.image σ, ?_⟩
  rw [Finset.coe_image, ← AlgEquiv.coe_toAlgHom, ← adjoin_map, hs]
  exact eq_top_iff.2 fun b _ => (mem_map _).2 ⟨σ.symm b, mem_top, by simp⟩

end HR

/-! ### The closure and the limits of a subfield -/

section Closure

variable {k G : Type*} [Field k] [Field G] [Algebra k G] {v : Valuation G ℝ≥0}

/-- **The closure is the field of limits.** If `v` takes a value other than `0` and `1`, then the closure `E'` of `E` (`T3StepCompletion.closureField`) is `approxSubfield v E` (`T3StepCriterion.approxSubfield`). -/
theorem toSubfield_closureField (hx : ∃ x : G, v x ≠ 0 ∧ v x ≠ 1) (E : IntermediateField k G) :
    (closureField v E).toSubfield = approxSubfield v E.toSubfield := by
  ext z
  change IsApprox v (E.toSubfield : Set G) z ↔ ∀ y : G, y ≠ 0 → ∃ c ∈ E.toSubfield, v (z - c) < v y
  constructor
  · intro h y hy
    exact h (v y) (zero_lt_iff.2 ((Valuation.ne_zero_iff v).2 hy))
  · intro h γ hγ
    obtain ⟨x, hx0, hx1⟩ := hx
    obtain ⟨u, hu0, hu1⟩ : ∃ u : G, v u ≠ 0 ∧ v u < 1 := by
      rcases lt_or_gt_of_ne hx1 with hlt | hgt
      · exact ⟨x, hx0, hlt⟩
      · refine ⟨x⁻¹, by rw [map_inv₀]; exact inv_ne_zero hx0, ?_⟩
        rw [map_inv₀]
        exact inv_lt_one_of_one_lt₀ hgt
    obtain ⟨n, hn⟩ := NNReal.exists_pow_lt_of_lt_one hγ hu1
    have hu : u ^ n ≠ 0 := pow_ne_zero _ fun h => hu0 (by rw [h, map_zero])
    obtain ⟨c, hc, hzc⟩ := h (u ^ n) hu
    exact ⟨c, hc, lt_trans hzc (by rwa [map_pow])⟩

/-- **The closure is each field with the same elements as the field of limits.** -/
theorem closureField_eq_of_toSubfield_eq (hx : ∃ x : G, v x ≠ 0 ∧ v x ≠ 1)
    {E E' : IntermediateField k G} (h : E'.toSubfield = approxSubfield v E.toSubfield) :
    closureField v E = E' :=
  toSubfield_injective (by rw [toSubfield_closureField hx, h])

/-- **The rationality of the closure passes to the field of limits.** If `E'` has the elements of `approxSubfield v E` (as in link L1) and the closure of `E` is a rational complete field, then `E'` is one. -/
theorem isRationalCompleteField_of_toSubfield_eq (hx : ∃ x : G, v x ≠ 0 ∧ v x ≠ 1)
    {E E' : IntermediateField k G} (h : E'.toSubfield = approxSubfield v E.toSubfield) {m : ℕ}
    (hE : IsRationalCompleteField k (v.comap (algebraMap (closureField v E) G)) m) :
    IsRationalCompleteField k (v.comap (algebraMap E' G)) m := by
  obtain rfl := closureField_eq_of_toSubfield_eq hx h
  exact hE

end Closure

/-! ### Link L9 -/

section Step

universe u

variable {p m : ℕ} [hp : Fact p.Prime] {k G Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p]
  [Field G] [Algebra k G] [CharP G p] {v : Valuation G ℝ≥0} {K : IntermediateField k G}

variable (v) in
/-- **The field `F` as a subfield of the closure.** The isomorphism over `k` from an intermediate field `F` of `K/k` to its image `E_0` in the closure `E'` of `E_0` in `G`. It is `a ↦ a`. -/
noncomputable def stepEquiv (F : IntermediateField k K) :
    F ≃ₐ[k] IntermediateField.restrict (le_closureField (v := v) (F.map K.val)) :=
  (F.equivMap K.val).trans (restrictAlgEquiv (le_closureField (v := v) (F.map K.val)))

omit [IsAlgClosed k] in
theorem coe_stepEquiv (F : IntermediateField k K) (a : F) :
    (((stepEquiv v F a : IntermediateField.restrict (le_closureField (v := v) (F.map K.val))) :
      closureField v (F.map K.val)) : G) = ((a : K) : G) :=
  rfl

/-- **Link L9: HR(`F`) gives the rationality of the closure** (Volume 9, Theorem 7.4.9, part 1, Theorem 6.11.8, part 1, of Chapter 6, and link L9 of the note A11). Let `G` be a complete rational complete field of rational rank `m` with `[G : G^p] = p^{m+1}`. Let `K` be an intermediate field of `G/k` with a valuation subring `V` equivalent to the restriction of `v`, and let `W` extend `V` to an algebraically closed field `Ω`, algebraic over `K`. Let `F` be an intermediate field of `K/k` with `K^p ⊆ F` that is a function field of transcendence degree `m + 1`, and let the closure `E'` of `F` in `G` contain `G^p`. If HR(`F`) holds for the restriction of `V`, then `E'` is a rational complete field of rational rank `m`. -/
theorem isRationalCompleteField_closureField_of_hasRationalHenselianSubfield
    (hG : IsRationalCompleteField k v m) (hcomp : IsSequentiallyComplete v)
    (hdeg : IsAnalyticRegime G p m) (F : IntermediateField k K) (hpK : ∀ x : K, x ^ p ∈ F)
    (hE : ∀ x : G, x ^ p ∈ closureField v (F.map K.val)) (hfun : IsFunctionField k F)
    (htr : Algebra.trdeg k F = (m + 1 : ℕ)) {V : ValuationSubring K}
    (hVK : (v.comap (algebraMap K G)).IsEquiv V.valuation) [Field Ω] [IsAlgClosed Ω]
    [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    {W : ValuationSubring Ω}
    (hW : W.comap (algebraMap K Ω) = V)
    (hHR : HasRationalHenselianSubfield m k F (V.comap (algebraMap F K)) W) :
    IsRationalCompleteField k (v.comap (algebraMap (closureField v (F.map K.val)) G)) m := by
  set E₀ := IntermediateField.restrict (le_closureField (v := v) (F.map K.val))
  let σ : F ≃ₐ[k] E₀ := stepEquiv v F
  let w : Valuation (closureField v (F.map K.val)) ℝ≥0 :=
    v.comap (algebraMap (closureField v (F.map K.val)) G)
  let V' : ValuationSubring E₀ := (w.comap (algebraMap E₀ (closureField v (F.map K.val)))).valuationSubring
  have hk : ∀ c : k, c ≠ 0 → w (algebraMap k (closureField v (F.map K.val)) c) = 1 :=
    fun c hc => hG.1 c hc
  let := algebraValuationSubring (v := w) (E := E₀) hk
  have := isScalarTower_valuationSubring (v := w) (E := E₀) hk
  let : Algebra E₀ Ω := ((algebraMap F Ω).comp (σ.symm : E₀ →+* F)).toAlgebra
  have hmap : ∀ y : E₀, algebraMap E₀ Ω y = algebraMap F Ω (σ.symm y) := fun _ => rfl
  have : IsScalarTower k E₀ Ω := IsScalarTower.of_algebraMap_eq fun c => by
    rw [hmap, AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply]
  have : Algebra.IsAlgebraic F K := ⟨fun x => IsAlgebraic.of_pow hp.out.pos
    (isAlgebraic_algebraMap (R := F) (A := K) ⟨x ^ p, hpK x⟩)⟩
  have : Algebra.IsAlgebraic F Ω := Algebra.IsAlgebraic.trans F K Ω
  have : Algebra.IsAlgebraic E₀ Ω :=
    Algebra.IsAlgebraic.of_ringHom_of_comp_eq (σ.symm : E₀ →+* F) (RingHom.id Ω)
      σ.symm.surjective Function.injective_id rfl
  have hmem : ∀ a : F, σ a ∈ V' ↔ a ∈ V.comap (algebraMap F K) := fun a => by
    rw [Valuation.mem_valuationSubring_iff, ValuationSubring.mem_comap,
      ← ValuationSubring.valuation_le_one_iff, ← hVK.le_one_iff_le_one]
    exact Iff.rfl
  have hW' : W.comap (algebraMap E₀ Ω) = V' := by
    ext y
    obtain ⟨a, rfl⟩ := σ.surjective y
    rw [ValuationSubring.mem_comap, hmem, ValuationSubring.mem_comap, ← hW,
      ValuationSubring.mem_comap, hmap, σ.symm_apply_apply, ← IsScalarTower.algebraMap_apply]
  have hHR' : HasRationalHenselianSubfield m k E₀ V' W :=
    hasRationalHenselianSubfield_of_algEquiv σ (fun a => by rw [hmap, σ.symm_apply_apply]) hmem
      hHR
  exact (hasRationalHenselianSubfield_iff_closureField hG hcomp hdeg hE
    (Valuation.isEquiv_valuation_valuationSubring _) (isFunctionField_of_algEquiv σ hfun)
    (σ.trdeg_eq.symm.trans htr) hW').1 hHR'

end Step

end T3StepTransport

end Singularity
