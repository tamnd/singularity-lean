/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Singularity.Valuation.T1Henselization
import Singularity.Valuation.T3ClosureAction
import Singularity.Valuation.T3ClosurePDegree

/-!
# The dense generator

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box B4 of the proof tree. It proves Steps B to E of the proof of part 2 of Theorem 7.3.4 of Volume 9 of the handbook (Theorem 6.6.3, part 2), and the step that ends the proof.

## Main results

* `Singularity.T3DenseGenerator.valuation_algEquiv_apply`: Step C. Over a henselian subfield `D` of the algebraically closed field `Ω`, each automorphism of the algebraic closure `D̃` of `D` in `Ω` over `D` keeps the valuation.
* `Singularity.T3DenseGenerator.exists_smul_ne`: Steps B to E. Let `D` be a henselian subfield of `Ω` that contains `K`, and let `y ∈ C` be separable over `D` with `y ∉ D`. Then some `σ ∈ G` has `σ̂ z = z` for each `z ∈ C ∩ D` and `σ̂ y ≠ y`.
* `Singularity.T3DenseGenerator.mem_of_forall_smul_eq`: the end of the proof of part 2. If `t' ∈ C ∩ D`, `y ∈ C` is separable over `D`, and each `σ ∈ G` with `σ̂ t' = t'` has `σ̂ y = y`, then `y ∈ D`.
* `Singularity.T3DenseGenerator.valuation_eq_of_isConjRoot_of_isApprox`: fact (F2). A closed subfield `D` of the sequentially complete field `Ω` is henselian: two conjugate elements over `D` have the same value.
* `Singularity.T3DenseGenerator.exists_finite_forall_mem_henselizationOver`: Theorem 7.3.4, parts 1 to 3 (Theorem 6.6.3), with no named hypothesis.

## The proof

Let `y ∉ D`. The element `y` is separable over `D`, so it has a conjugate `y'' ≠ y` over `D`, and some automorphism `τ` of `D̃` over `D` maps `y` to `y''` (Step B). Over the henselian field `D` conjugate elements have the same values, and `τ z` is a conjugate of `z`, so `τ` keeps the valuation on `D̃` (Step C). The field `K̃` lies in `D̃`, and `τ` maps it onto itself, so the restriction `σ` of `τ` lies in `G` (Step D). The maps `σ̂` and `τ` keep the valuation and agree on `K̃`, so they agree on `C ∩ D̃` (Step E). So `σ̂` fixes `C ∩ D` and moves `y`.

Here a field `D` is henselian when two conjugate elements over `D` in `Ω` have the same value, as in `Singularity.T3AxSenTate.IsHenselianIn`. The field `D` of the proof is the closure of `k(B, t')`, so it is closed, and fact (F2) says that it is henselian. If the valuation of `D` is not trivial, then `D` is a complete normed field, and the norm of `Ω` on the algebraic closure of `D` is the spectral norm, which depends only on the minimal polynomial (`Singularity.T3ClosurePDegree.isHenselianIn_of_isClosed`). If the valuation of `D` is trivial, then each nonzero element that is integral over `D` has the value `1`. For a field whose valuation ring is a henselian local ring, Step C is `Singularity.T3DenseGenerator.valuation_algEquiv_apply`: then conjugate separable elements have the same values (`Singularity.valuation_aeval_eq_of_isConjRoot`), and a `p^n`-th power of each element of `D̃` is separable over `D`.

## The scope

* The proof of part 2 in the handbook first shows that `F̂ = D(a')` with (F1). This file does not need it: it applies the argument to each element `y` of `F`, which is separable over `D` since `F` is separable over `k(x, t')`.
* The group `G` is `Singularity.T3ClosureAction.isometryGroup`, the group of the automorphisms of `K̃` over `K` that keep the valuation. So Step D does not use Lemma 7.3.3, part 1.
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it, and it does not prove a part of a proof of it.

## References

* The handbook, Volume 9, Section 7.2, fact (F2), and Section 7.3, Theorem 7.3.4, proof of part 2 (Theorem 6.6.3).
* S. Bosch, U. Güntzer, R. Remmert, Non-Archimedean Analysis, Theorem 3.2.1/2 (the spectral norm), for (F2).
-/

open scoped NNReal Polynomial

open Polynomial IntermediateField

namespace Singularity

namespace T3DenseGenerator

open T3ActionClosure T3ClosureAction

/-! ### Closed subfields are henselian -/

section Closed

variable {Ω : Type*} [Field Ω] (v : Valuation Ω ℝ≥0) {K : Type*} [Field K] [Algebra K Ω]

/-- **A closed subfield is complete.** -/
theorem isSequentiallyComplete_of_isApprox (hv : IsSequentiallyComplete v) (D : IntermediateField K Ω)
    (hD : ∀ y, IsApprox v (D : Set Ω) y → y ∈ D) :
    IsSequentiallyComplete (v.comap (algebraMap D Ω)) := by
  intro a ha
  obtain ⟨x, hx⟩ := hv (fun n => (a n : Ω)) fun ε hε => by
    obtain ⟨N, hN⟩ := ha ε hε
    exact ⟨N, fun i j hi hj => by simpa using hN i j hi hj⟩
  have hxD : x ∈ D := hD x fun γ hγ => by
    obtain ⟨N, hN⟩ := hx γ hγ
    exact ⟨a N, (a N).2, by rw [v.map_sub_swap]; exact hN N le_rfl⟩
  refine ⟨⟨x, hxD⟩, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := hx ε hε
  exact ⟨N, fun i hi => by simpa using hN i hi⟩

omit [Field K] [Algebra K Ω] in
/-- **Sequential completeness gives a complete space.** Let `Ω` be a valued field with values in `ℝ≥0` and a valuation that is not trivial. If each Cauchy sequence for the valuation has a limit, then `Ω` is a complete uniform space. -/
theorem completeSpace_of_isSequentiallyComplete {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0]
    [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial]
    (hv : IsSequentiallyComplete (Valued.v : Valuation Ω ℝ≥0)) : CompleteSpace Ω := by
  let := T3CompletionDegree.rankOne (Valued.v : Valuation Ω ℝ≥0)
  let := Valued.toNormedField Ω ℝ≥0
  refine Metric.complete_of_cauchySeq_tendsto fun a ha => ?_
  obtain ⟨x, hx⟩ := hv a fun ε hε => by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 ha ε (by exact_mod_cast hε)
    refine ⟨N, fun i j hi hj => ?_⟩
    have h := hN i hi j hj
    rw [dist_eq_norm, T3CompletionDegree.norm_eq] at h
    exact_mod_cast h
  refine ⟨x, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := hx ⟨ε, hε.le⟩ hε
  refine ⟨N, fun i hi => ?_⟩
  rw [dist_eq_norm, T3CompletionDegree.norm_eq]
  exact_mod_cast hN i hi

/-- **Integral elements over a field with small values.** Let the values on `D` be at most `1`. Then each element of `Ω` that is integral over `D` has a value at most `1`. -/
theorem valuation_le_one_of_isIntegral {D : IntermediateField K Ω} (hD1 : ∀ d ∈ D, v d ≤ 1)
    {x : Ω} (hx : IsIntegral D x) : v x ≤ 1 := by
  obtain ⟨f, hm, hf⟩ := hx
  by_contra! h
  by_cases hn : f.natDegree = 0
  · rw [Polynomial.natDegree_eq_zero] at hn
    obtain ⟨c, rfl⟩ := hn
    have hc : c = 1 := by rwa [Polynomial.Monic, leadingCoeff_C] at hm
    simp [hc] at hf
  simp only [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, map_one,
    one_mul, add_eq_zero_iff_eq_neg] at hf
  apply_fun v at hf
  simp only [Valuation.map_neg, map_pow] at hf
  refine absurd hf (ne_of_lt (v.map_sum_lt ?_ ?_))
  · simp [hn, (h.trans' zero_lt_one).ne']
  · simp only [Finset.mem_range, map_mul, map_pow]
    intro i hi
    exact mul_lt_of_le_one_of_lt (hD1 _ (f.coeff i).2) (pow_lt_pow_right₀ h hi)

/-- **Conjugates over a field with small values.** Let the values on `D` be at most `1`. Then two conjugate elements over `D` have the same value. Each nonzero integral element `x` has a value `1`, because `x` and `x⁻¹` are integral. -/
theorem valuation_eq_of_isConjRoot_of_le_one {D : IntermediateField K Ω} (hD1 : ∀ d ∈ D, v d ≤ 1)
    {x y : Ω} (hx : IsIntegral D x) (hxy : IsConjRoot D x y) : v y = v x := by
  have hy : IsIntegral D y := hxy.isIntegral hx
  have h1 : ∀ z : Ω, IsIntegral D z → z ≠ 0 → v z = 1 := by
    intro z hz hz0
    have hz' : IsIntegral D z⁻¹ := hz.inv
    have a := valuation_le_one_of_isIntegral v hD1 hz
    have b := valuation_le_one_of_isIntegral v hD1 hz'
    rw [map_inv₀] at b
    have hpos : 0 < v z := v.pos_iff.2 hz0
    exact le_antisymm a ((inv_le_one₀ hpos).1 b)
  by_cases hx0 : x = 0
  · subst hx0
    have h := hxy.aeval_eq_zero
    rw [minpoly.zero, aeval_X] at h
    rw [h]
  · have hy0 : y ≠ 0 := by
      rintro rfl
      have h := hxy.symm.aeval_eq_zero
      rw [minpoly.zero, aeval_X] at h
      exact hx0 h
    rw [h1 x hx hx0, h1 y hy hy0]

/-- **A closed subfield is henselian** (Volume 9, Theorem 7.3.4, Step C of the proof of part 2, which is Theorem 6.6.3, of the handbook, with fact (F2) of Section 7.2). Let `Ω` be sequentially complete, and let `D` be a closed subfield. Then two conjugate elements over `D` have the same value. If the valuation of `D` is not trivial, this is `Singularity.T3ClosurePDegree.isHenselianIn_of_isClosed`, the spectral norm argument. If it is trivial, each nonzero element that is integral over `D` has the value `1`. -/
theorem valuation_eq_of_isConjRoot_of_isApprox (hv : IsSequentiallyComplete v)
    (D : IntermediateField K Ω) (hD : ∀ y, IsApprox v (D : Set Ω) y → y ∈ D) {x y : Ω}
    (hx : IsIntegral D x) (hxy : IsConjRoot D x y) : v y = v x := by
  by_cases hDv : ∃ d ∈ D, v d ≠ 0 ∧ v d ≠ 1
  · let : Valued Ω ℝ≥0 := Valued.mk' v
    have : (Valued.v : Valuation Ω ℝ≥0).IsNontrivial := by
      obtain ⟨d, -, h0, h1⟩ := hDv
      exact ⟨⟨d, h0, h1⟩⟩
    have : CompleteSpace Ω := completeSpace_of_isSequentiallyComplete hv
    have hc : IsClosed ((D.toSubfield : Subfield Ω) : Set Ω) := by
      refine isClosed_of_closure_subset fun z hz => hD z fun γ hγ => ?_
      exact T3PDegreeAtMostM.mem_closure_iff_valuation.1 hz γ hγ
    exact T3ClosurePDegree.isHenselianIn_of_isClosed hc hDv x y hx hxy
  · push Not at hDv
    refine valuation_eq_of_isConjRoot_of_le_one v (fun d hd => ?_) hx hxy
    by_cases h0 : v d = 0
    · rw [h0]
      exact zero_le_one
    · exact (hDv d hd h0).le

end Closed

/-! ### Step C: the automorphisms keep the valuation -/

section StepC

variable {Ω : Type*} [Field Ω] [IsAlgClosed Ω] (v : Valuation Ω ℝ≥0)
variable {E : Type*} [Field E] [Algebra E Ω] [HenselianLocalRing (v.valuationSubring.comap (algebraMap E Ω))]

/-- Step C for a separable element. -/
theorem valuation_algEquiv_apply_of_isSeparable
    (τ : algebraicClosure E Ω ≃ₐ[E] algebraicClosure E Ω) {z : algebraicClosure E Ω}
    (hz : IsSeparable E z) : v (τ z : Ω) = v (z : Ω) := by
  have hconj : IsConjRoot E ((algebraicClosure E Ω).val z) ((algebraicClosure E Ω).val (τ z)) :=
    (isConjRoot_algHom_iff_of_injective (f := (algebraicClosure E Ω).val)
      (algebraicClosure E Ω).val.injective).2 (isConjRoot_of_algEquiv z τ)
  have hzΩ : IsSeparable E ((algebraicClosure E Ω).val z) := by
    unfold IsSeparable
    rw [minpoly.algHom_eq (algebraicClosure E Ω).val (algebraicClosure E Ω).val.injective z]
    exact hz
  have h := valuation_aeval_eq_of_isConjRoot v hzΩ (IsAlgClosed.splits _) hconj X
  simpa using h

/-- **Step C** (Volume 9, Theorem 7.3.4, Step C of the proof of part 2, which is Theorem 6.6.3, of the handbook). Let `E` be a subfield of the algebraically closed field `Ω` whose valuation ring is henselian. Then each automorphism `τ` of the algebraic closure of `E` in `Ω` over `E` keeps the valuation. For a separable element this is the uniqueness of the extension of the valuation. A `q^n`-th power of each element, with `q` the exponential characteristic, is separable. -/
theorem valuation_algEquiv_apply (τ : algebraicClosure E Ω ≃ₐ[E] algebraicClosure E Ω)
    (z : algebraicClosure E Ω) : v (τ z : Ω) = v (z : Ω) := by
  let S := separableClosure E (algebraicClosure E Ω)
  let q := ringExpChar S
  obtain ⟨n, s, hs⟩ := IsPurelyInseparable.pow_mem S q z
  have hsep : IsSeparable E (algebraMap S (algebraicClosure E Ω) s) :=
    mem_separableClosure_iff.1 s.2
  have h1 := valuation_algEquiv_apply_of_isSeparable v τ hsep
  rw [hs, map_pow, IntermediateField.coe_pow, IntermediateField.coe_pow, map_pow, map_pow] at h1
  exact (pow_left_inj₀ zero_le zero_le (pow_ne_zero n (expChar_pos S q).ne')).1 h1

omit [IsAlgClosed Ω] [HenselianLocalRing (v.valuationSubring.comap (algebraMap E Ω))] in
/-- **Step C, for a field whose conjugates have equal values** (Volume 9, Theorem 7.3.4, Step C of the proof of part 2, which is Theorem 6.6.3, of the handbook). Let two conjugate elements over `E` in `Ω` have the same value. Then each automorphism `τ` of the algebraic closure of `E` in `Ω` over `E` keeps the valuation, because `τ z` is a conjugate of `z`. -/
theorem valuation_algEquiv_apply_of_isConjRoot
    (hE : ∀ x y : Ω, IsIntegral E x → IsConjRoot E x y → v y = v x)
    (τ : algebraicClosure E Ω ≃ₐ[E] algebraicClosure E Ω) (z : algebraicClosure E Ω) :
    v (τ z : Ω) = v (z : Ω) := by
  have hconj : IsConjRoot E ((algebraicClosure E Ω).val z) ((algebraicClosure E Ω).val (τ z)) :=
    (isConjRoot_algHom_iff_of_injective (f := (algebraicClosure E Ω).val)
      (algebraicClosure E Ω).val.injective).2 (isConjRoot_of_algEquiv z τ)
  exact hE _ _ (mem_algebraicClosure_iff'.1 z.2) hconj

end StepC

/-! ### Steps B to E -/

section Steps

variable {Ω : Type*} [Field Ω] [IsAlgClosed Ω] (v : Valuation Ω ℝ≥0) [Fact (IsSequentiallyComplete v)]
variable {K : Subfield Ω}

/-- **Steps B to E** (Volume 9, Theorem 7.3.4, Steps B to E of the proof of part 2, which is Theorem 6.6.3, of the handbook). Let `Ω` be algebraically closed and sequentially complete, let `C` be the closure of the algebraic closure `K̃` of `K` in `Ω`, and let `G` act on `C`. Let `D ⊇ K` be a subfield of `Ω` whose valuation ring is henselian, and let `y ∈ C` be separable over `D` with `y ∉ D`. Then some `σ ∈ G` has `σ̂ z = z` for each `z ∈ C ∩ D`, and `σ̂ y ≠ y`. -/
theorem exists_smul_ne (D : IntermediateField K Ω)
    (hD : ∀ x y : Ω, IsIntegral D x → IsConjRoot D x y → v y = v x)
    (y : fieldClosure v (algebraicClosure K Ω)) (hyD : (y : Ω) ∉ D)
    (hsep : IsSeparable D (y : Ω)) :
    ∃ σ : isometryGroup v K, (∀ z : fieldClosure v (algebraicClosure K Ω), (z : Ω) ∈ D →
      σ • z = z) ∧ σ • y ≠ y := by
  let L := algebraicClosure D Ω
  let A := algebraicClosure K Ω
  -- Step B: a conjugate `y''` of `y` and an automorphism `τ` of `D̃` with `τ y = y''`.
  have hyD' : (y : Ω) ∉ (⊥ : Subalgebra D Ω) := fun h => by
    obtain ⟨d, hd⟩ := Algebra.mem_bot.1 h
    rw [← hd] at hyD
    exact hyD d.2
  obtain ⟨y'', hne, hconj⟩ :=
    (notMem_iff_exists_ne_and_isConjRoot hsep (IsAlgClosed.splits _)).1 hyD'
  have hyL : (y : Ω) ∈ L := mem_algebraicClosure_iff'.2 hsep.isIntegral
  have hy''L : y'' ∈ L := mem_algebraicClosure_iff'.2 (hconj.isIntegral hsep.isIntegral)
  set yL : L := ⟨y, hyL⟩
  set y''L : L := ⟨y'', hy''L⟩
  have hev : aeval y''L (minpoly D yL) = 0 := by
    have h1 : L.val (aeval y''L (minpoly D yL)) = 0 := by
      rw [← aeval_algHom_apply, ← minpoly.algHom_eq L.val Subtype.val_injective yL]
      exact hconj.aeval_eq_zero
    exact (map_eq_zero L.val).1 h1
  obtain ⟨τ, hτ⟩ := minpoly.exists_algEquiv_of_root' (K := D)
    (Algebra.IsAlgebraic.isAlgebraic yL) hev
  -- Step C: `τ` keeps the valuation.
  have hτv : ∀ z : L, v (τ z : Ω) = v (z : Ω) := valuation_algEquiv_apply_of_isConjRoot v hD τ
  -- Step D: `τ` maps `K̃` onto itself, so its restriction `σ` lies in `G`.
  have hAL : ∀ w : A, (w : Ω) ∈ L := fun w =>
    mem_algebraicClosure_iff.2 ((mem_algebraicClosure_iff.1 w.2).tower_top D)
  have hτA : ∀ w : A, (τ ⟨w, hAL w⟩ : Ω) ∈ A := by
    intro w
    have hw : IsIntegral K (w : Ω) := mem_algebraicClosure_iff'.1 w.2
    refine mem_algebraicClosure_iff.2 ⟨minpoly K (w : Ω), minpoly.ne_zero hw, ?_⟩
    have h0 : aeval (⟨w, hAL w⟩ : L) ((minpoly K (w : Ω)).map (algebraMap K D)) = 0 := by
      have h1 : L.val (aeval (⟨w, hAL w⟩ : L) ((minpoly K (w : Ω)).map (algebraMap K D))) = 0 := by
        rw [← aeval_algHom_apply]
        change aeval (w : Ω) ((minpoly K (w : Ω)).map (algebraMap K D)) = 0
        rw [aeval_map_algebraMap, minpoly.aeval]
      exact (map_eq_zero L.val).1 h1
    have h1 : aeval (τ ⟨w, hAL w⟩) ((minpoly K (w : Ω)).map (algebraMap K D)) = 0 := by
      rw [← AlgEquiv.coe_toAlgHom, aeval_algHom_apply, h0, map_zero]
    have h2 := congrArg L.val h1
    rw [← aeval_algHom_apply, map_zero] at h2
    change aeval (τ ⟨w, hAL w⟩ : Ω) ((minpoly K (w : Ω)).map (algebraMap K D)) = 0 at h2
    rwa [aeval_map_algebraMap] at h2
  let φ : A →ₐ[K] A :=
    { toFun := fun w => ⟨τ ⟨w, hAL w⟩, hτA w⟩
      map_one' := Subtype.ext <| by
        change ((τ (1 : L) : L) : Ω) = 1
        rw [map_one]
        rfl
      map_mul' := fun w w' => Subtype.ext <| by
        change ((τ (⟨w, hAL w⟩ * ⟨w', hAL w'⟩) : L) : Ω) = _
        rw [map_mul]
        rfl
      map_zero' := Subtype.ext <| by
        change ((τ (0 : L) : L) : Ω) = 0
        rw [map_zero]
        rfl
      map_add' := fun w w' => Subtype.ext <| by
        change ((τ (⟨w, hAL w⟩ + ⟨w', hAL w'⟩) : L) : Ω) = _
        rw [map_add]
        rfl
      commutes' := fun c => Subtype.ext <| by
        change ((τ (algebraMap D L (algebraMap K D c)) : L) : Ω) = _
        rw [AlgEquiv.commutes]
        rfl }
  let σ₀ : A ≃ₐ[K] A := AlgEquiv.ofBijective φ (Algebra.IsAlgebraic.algHom_bijective φ)
  have hσ₀ : ∀ w : A, algebraMap A Ω (σ₀ w) = (τ ⟨w, hAL w⟩ : Ω) := fun _ => rfl
  let σ : isometryGroup v K := ⟨σ₀, fun w => by
    rw [hσ₀]
    exact hτv _⟩
  -- Step E: `σ̂` agrees with `τ` on `C ∩ D̃`.
  have hE : ∀ (z : fieldClosure v A) (hz : (z : Ω) ∈ L), ((σ • z : fieldClosure v A) : Ω) =
      (τ ⟨z, hz⟩ : Ω) := by
    intro z hz
    have hext : IsExtValue v (fun w : A => σ • w) (z : Ω) (τ ⟨z, hz⟩ : Ω) := by
      intro γ hγ
      obtain ⟨w, hw⟩ := exists_valuation_sub_lt v z.2 hγ
      refine ⟨w, hw, ?_⟩
      have e : (τ ⟨z, hz⟩ : Ω) - algebraMap A Ω (σ • w) =
          ((τ (⟨z, hz⟩ - ⟨w, hAL w⟩) : L) : Ω) := by
        rw [map_sub]
        rfl
      rw [e, hτv]
      exact hw
    exact (isExtValue_extSMul v σ z).unique v
      (valuation_smul_sub_smul v (isIsometricAction_isometryGroup v K) σ) hext
  refine ⟨σ, fun z hz => ?_, fun h => ?_⟩
  · have hzL : (z : Ω) ∈ L := L.algebraMap_mem ⟨z, hz⟩
    refine Subtype.ext ((hE z hzL).trans ?_)
    change ((τ (algebraMap D L ⟨z, hz⟩) : L) : Ω) = z
    rw [AlgEquiv.commutes]
    rfl
  · have h2 := hE y hyL
    rw [h, hτ] at h2
    exact hne h2

/-- **The end of the proof of part 2** (Volume 9, Theorem 7.3.4, proof of part 2, which is Theorem 6.6.3, of the handbook). Let `D ⊇ K` be a subfield of `Ω` whose valuation ring is henselian, let `t' ∈ C ∩ D`, and let `y ∈ C` be separable over `D`. If each `σ ∈ G` with `σ̂ t' = t'` has `σ̂ y = y`, then `y ∈ D`. -/
theorem mem_of_forall_smul_eq (D : IntermediateField K Ω)
    (hD : ∀ x y : Ω, IsIntegral D x → IsConjRoot D x y → v y = v x)
    (t' y : fieldClosure v (algebraicClosure K Ω)) (ht' : (t' : Ω) ∈ D)
    (hsep : IsSeparable D (y : Ω))
    (hfix : ∀ σ : isometryGroup v K, σ • t' = t' → σ • y = y) : (y : Ω) ∈ D := by
  by_contra hyD
  obtain ⟨σ, h1, h2⟩ := exists_smul_ne v D hD y hyD hsep
  exact h2 (hfix σ (h1 t' ht'))

end Steps

/-! ### Step 0: clearing the denominators -/

section Denominators

variable {K' L : Type*} [Field K'] [Field L] [Algebra K' L]

/-- **A common denominator** (Volume 9, Theorem 7.3.4, Step 0 of the proof, which is Theorem 6.6.3, of the handbook). For finitely many elements `c_i` of `K'(t)` there is `q ∈ K'[T]` with `q(t) ≠ 0` and `q(t) c_i = r_i(t)` with `r_i ∈ K'[T]`. -/
theorem exists_aeval_mul_eq (t : L) (c : ℕ → L) (hc : ∀ i, c i ∈ K'⟮t⟯) (N : ℕ) :
    ∃ (q : K'[X]) (r : ℕ → K'[X]), aeval t q ≠ 0 ∧ ∀ i < N, aeval t q * c i = aeval t (r i) := by
  induction N with
  | zero => exact ⟨1, fun _ => 0, by simp, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ N ih =>
    obtain ⟨q, r, hq, hr⟩ := ih
    obtain ⟨r', s', hrs⟩ := (mem_adjoin_simple_iff K' (c N)).1 (hc N)
    by_cases hs : aeval t s' = 0
    · refine ⟨q, fun i => if i = N then 0 else r i, hq, fun i hi => ?_⟩
      dsimp only
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · rw [if_neg hi.ne]
        exact hr i hi
      · rw [if_pos rfl, hrs, hs, div_zero, mul_zero, map_zero]
    · refine ⟨q * s', fun i => if i = N then q * r' else r i * s', ?_, fun i hi => ?_⟩
      · rw [map_mul]
        exact mul_ne_zero hq hs
      dsimp only
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · rw [if_neg hi.ne, map_mul, map_mul, ← hr i hi]
        ring
      · rw [if_pos rfl, map_mul, map_mul, hrs]
        field_simp

end Denominators

/-! ### Theorem 7.3.4, part 2 -/

section Assembly

open T3PrimitiveElement Singularity.Algebra

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {Ω : Type*} [Field Ω] [Algebra F Ω]
  [Algebra k Ω] [IsScalarTower k F Ω]

/-- The image in `Ω` of a subfield `S` of `F`. -/
abbrev imageField (S : IntermediateField k F) : Subfield Ω :=
  S.toSubfield.map (algebraMap F Ω)

theorem algebraMap_mem_imageField {S : IntermediateField k F} {y : F} (hy : y ∈ S) :
    algebraMap F Ω y ∈ (imageField S : Subfield Ω) :=
  Subfield.mem_map.2 ⟨y, hy, rfl⟩

/-- **Step 0** (Volume 9, Theorem 7.3.4, Step 0 of the proof, which is Theorem 6.6.3, of the handbook). Let `a` be separable over `k(B, t)`. Let `ψ : F → C` be a ring map, and `K₀` a subfield of `C` that contains `ψ(k(B))`. Then there is `f ∈ K₀[T, Y]` with `f(ψ t, ψ a) = 0` and `∂f/∂Y (ψ t, ψ a) ≠ 0`. -/
theorem exists_poly {M : Type*} [Field M] (ψ : F →+* M) (K₀ : Subfield M) (B : Set F) (t a : F)
    (hK₀ : ∀ y ∈ IntermediateField.adjoin k B, ψ y ∈ K₀)
    (hsep : IsSeparable (IntermediateField.adjoin k (insert t B)) a) :
    ∃ f : M[X][X], (∀ i j, (f.coeff i).coeff j ∈ K₀) ∧ f.evalEval (ψ t) (ψ a) = 0 ∧
      (derivative f).evalEval (ψ t) (ψ a) ≠ 0 := by
  set K' := IntermediateField.adjoin k B
  set E := IntermediateField.adjoin k (insert t B)
  set μ := minpoly E a
  set N := μ.natDegree + 1
  have hE : (IntermediateField.adjoin K' {t}).restrictScalars k = E := by
    rw [IntermediateField.adjoin_adjoin_left, Set.union_comm, ← Set.insert_eq]
  have hsub : ∀ x ∈ E, x ∈ K'⟮t⟯ := by
    rw [← hE]
    exact fun x hx => hx
  have hc : ∀ i, ((μ.coeff i : E) : F) ∈ K'⟮t⟯ := fun i => hsub _ (μ.coeff i).2
  obtain ⟨q, r, hq, hr⟩ := exists_aeval_mul_eq t (fun i => ((μ.coeff i : E) : F)) hc N
  set g : F[X][X] := ∑ i ∈ Finset.range N, monomial i ((r i).map (algebraMap K' F))
  have hgc : ∀ i, g.coeff i = if i ∈ Finset.range N then (r i).map (algebraMap K' F) else 0 := by
    intro i
    simp only [g, finsetSum_coeff, coeff_monomial]
    rw [Finset.sum_ite_eq']
  have hh : g.map (evalRingHom t) = C (aeval t q) * μ.map (algebraMap E F) := by
    ext i
    rw [coeff_map, hgc, coeff_C_mul, coeff_map]
    split_ifs with hi
    · rw [coe_evalRingHom, eval_map_algebraMap, ← hr i (Finset.mem_range.1 hi)]
      rfl
    · have : μ.natDegree < i := by
        rw [Finset.mem_range, not_lt] at hi
        exact Nat.lt_of_succ_le hi
      rw [coeff_eq_zero_of_natDegree_lt this, map_zero, map_zero, mul_zero]
  have hμ : aeval a μ = 0 := minpoly.aeval E a
  have hμ' : aeval a (derivative μ) ≠ 0 := hsep.aeval_derivative_ne_zero hμ
  have hg0 : g.evalEval t a = 0 := by
    rw [← map_evalRingHom_eval, hh, eval_mul, eval_C, eval_map_algebraMap, hμ, mul_zero]
  have hg1 : (derivative g).evalEval t a ≠ 0 := by
    rw [← map_evalRingHom_eval, ← derivative_map, hh, derivative_C_mul, eval_mul, eval_C,
      derivative_map, eval_map_algebraMap]
    exact mul_ne_zero hq hμ'
  refine ⟨g.map (mapRingHom ψ), fun i j => ?_, ?_, ?_⟩
  · rw [coeff_map, coe_mapRingHom, coeff_map, hgc]
    split_ifs
    · rw [coeff_map]
      exact hK₀ _ ((r i).coeff j).2
    · rw [coeff_zero, map_zero]
      exact K₀.zero_mem
  · rw [map_mapRingHom_evalEval, hg0, map_zero]
  · rw [derivative_map, map_mapRingHom_evalEval]
    exact (map_ne_zero ψ).2 hg1

variable [IsAlgClosed Ω] (v : Valuation Ω ℝ≥0) [Fact (IsSequentiallyComplete v)]
variable {p : ℕ} [Fact p.Prime] [CharP F p] [DecidableEq F] [Algebra.EssFiniteType k F]

/-- **Theorem 7.3.4, parts 1 and 2** (Volume 9 of the handbook, which is Theorem 6.6.3, parts 1 and 2). Let `Ω` be algebraically closed and sequentially complete, and let `F` be a field between `k` and `Ω`, finitely generated over `k`. Let `v` be trivial on `k`. Let `insert t B` be a `p`-basis of `F` over `k` with `t ∉ B`, let `F = k(B, t, a)`, and put `K = k(B)`. Assume that `F ⊆ C`, the closure of the algebraic closure `K̃` of `K` in `Ω`. Then there is a finite set `Λ ⊆ k` such that for each `λ ∈ k \ Λ` the element `t' = a + λ t` has these properties: `insert t' B` is a `p`-basis of `F`, `F` is separable over `k(B, t')`, and `k(B, t')` is dense in `F`. Fact (F2) of Section 7.2 enters through `Singularity.T3DenseGenerator.valuation_eq_of_isConjRoot_of_isApprox`. -/
theorem exists_finite_forall_isApprox (hk : ∀ c : k, c ≠ 0 → v (algebraMap k Ω c) = 1)
    {B : Finset F} {t : F} (htB : t ∉ B) (hB : IsPBasis k p (insert t B)) (a : F)
    (hgen : IntermediateField.adjoin k (insert a (insert t (B : Set F))) = ⊤)
    (hC : ∀ y : F, algebraMap F Ω y ∈
      fieldClosure v (algebraicClosure (imageField (Ω := Ω) (IntermediateField.adjoin k (B : Set F))) Ω)) :
    ∃ Λ : Set k, Λ.Finite ∧ ∀ l : k, l ∉ Λ →
      IsPBasis k p (insert (a + algebraMap k F l * t) B) ∧
      Algebra.IsSeparable
        (IntermediateField.adjoin k ((insert (a + algebraMap k F l * t) B : Finset F) : Set F)) F ∧
      ∀ y : F, IsApprox v (imageField (Ω := Ω) (IntermediateField.adjoin k
        ((insert (a + algebraMap k F l * t) B : Finset F) : Set F)) : Set Ω) (algebraMap F Ω y) := by
  set K' := IntermediateField.adjoin k (B : Set F)
  set K : Subfield Ω := imageField K'
  set C := fieldClosure v (algebraicClosure K Ω)
  let ψ : F →+* C := (algebraMap F Ω).codRestrict C hC
  have hψ : ∀ y, ((ψ y : C) : Ω) = algebraMap F Ω y := fun _ => rfl
  set K₀ : Subfield C := K.comap C.subtype
  set kC : Subfield C := (algebraMap k Ω).fieldRange.comap C.subtype
  have hK'K₀ : ∀ y ∈ K', ψ y ∈ K₀ := fun y hy => algebraMap_mem_imageField hy
  have hK₀ : ∀ σ : isometryGroup v K, ∀ c ∈ K₀, σ • c = c := fun σ c hc =>
    smul_eq_self_of_mem_range v K σ c ⟨⟨(c : Ω), hc⟩, rfl⟩
  have hkK₀ : kC ≤ K₀ := by
    intro c hc
    obtain ⟨l, hl⟩ := RingHom.mem_fieldRange.1 hc
    change (c : Ω) ∈ K
    rw [show (c : Ω) = algebraMap k Ω l from hl.symm, IsScalarTower.algebraMap_apply k F Ω]
    exact algebraMap_mem_imageField (K'.algebraMap_mem l)
  have hkC : ∀ c ∈ kC, c ≠ 0 → v (c : Ω) = 1 := by
    intro c hc hc0
    obtain ⟨l, hl⟩ := RingHom.mem_fieldRange.1 hc
    have hl0 : l ≠ 0 := by
      rintro rfl
      exact hc0 (Subtype.ext (hl.symm.trans (map_zero _)))
    rw [show (c : Ω) = algebraMap k Ω l from hl.symm]
    exact hk l hl0
  -- Step 0.
  have hsep0 : IsSeparable (IntermediateField.adjoin k (insert t (B : Set F))) a := by
    have := T1PBasisExists.isSeparable_adjoin_of_isPBasis hB
    rw [Finset.coe_insert] at this
    exact Algebra.IsSeparable.isSeparable _ a
  obtain ⟨f, hf, hf0, hf1⟩ := exists_poly ψ K₀ (B : Set F) t a hK'K₀ hsep0
  have hfin := finite_stabilizer_ne_closure v K K₀ kC hkK₀ hK₀ hkC (ψ t) (ψ a) f hf hf0 hf1
  set ι : k → C := fun l => ψ (algebraMap k F l)
  have hι : Function.Injective ι := ψ.injective.comp (algebraMap k F).injective
  obtain ⟨Λ₀, hΛ₀, hpart1⟩ := exists_forall_ne_isPBasis htB hB a
  refine ⟨Λ₀ ∪ ι ⁻¹' _, hΛ₀.finite.union (hfin.preimage hι.injOn), fun l hl => ?_⟩
  rw [Set.mem_union, not_or] at hl
  obtain ⟨hpb, hsepl⟩ := hpart1 l hl.1
  refine ⟨hpb, hsepl, fun y => ?_⟩
  set t' := a + algebraMap k F l * t
  set E' := IntermediateField.adjoin k ((insert t' B : Finset F) : Set F)
  -- The stabilizer of `t'` fixes `t` and `a`.
  have hιk : ι l ∈ kC := by
    change ((ψ (algebraMap k F l) : C) : Ω) ∈ (algebraMap k Ω).fieldRange
    rw [hψ, ← IsScalarTower.algebraMap_apply]
    exact RingHom.mem_fieldRange.2 ⟨l, rfl⟩
  have hstab : MulAction.stabilizer (isometryGroup v K) (ψ t') =
      MulAction.stabilizer (isometryGroup v K) (ψ t) ⊓ MulAction.stabilizer (isometryGroup v K) (ψ a) := by
    have e : ψ t' = ψ a + ι l * ψ t := by
      simp only [t', ι, map_add, map_mul]
    rw [e]
    by_contra hne
    exact hl.2 (show ι l ∈ kC ∧ _ from ⟨hιk, hne⟩)
  -- The closure `D` of `k(B, t')`.
  have hK'E' : K' ≤ E' := IntermediateField.adjoin_le_iff.2 fun x hx =>
    IntermediateField.subset_adjoin k _ (by rw [Finset.coe_insert]; exact Set.mem_insert_of_mem _ hx)
  set D₀ : Subfield Ω := approxClosure v (imageField E')
  have hKD₀ : ∀ c : K, algebraMap K Ω c ∈ D₀ := by
    rintro ⟨c, hc⟩
    obtain ⟨x, hx, rfl⟩ := Subfield.mem_map.1 hc
    exact le_approxClosure v _ (algebraMap_mem_imageField (hK'E' hx))
  set D : IntermediateField K Ω := D₀.toIntermediateField hKD₀
  have hDc : ∀ z, IsApprox v (D : Set Ω) z → z ∈ D := fun z hz =>
    mem_approxClosure_of_isApprox v hz
  have hDh : ∀ x z : Ω, IsIntegral D x → IsConjRoot D x z → v z = v x := fun x z hx hxz =>
    valuation_eq_of_isConjRoot_of_isApprox v Fact.out D hDc hx hxz
  have ht'D : ((ψ t' : C) : Ω) ∈ D :=
    le_approxClosure v _ (algebraMap_mem_imageField (IntermediateField.subset_adjoin k _
      (by rw [Finset.coe_insert]; exact Set.mem_insert _ _)))
  -- `y` is separable over `D`.
  have hsepy : IsSeparable D ((ψ y : C) : Ω) := by
    have hy : IsSeparable E' y := Algebra.IsSeparable.isSeparable E' y
    let θ : E' →+* D := ((algebraMap F Ω).comp (algebraMap E' F)).codRestrict D fun x =>
      le_approxClosure v _ (algebraMap_mem_imageField x.2)
    have hθ : (algebraMap D Ω).comp θ = (algebraMap F Ω).comp (algebraMap E' F) :=
      RingHom.ext fun _ => rfl
    have hdvd : minpoly D ((ψ y : C) : Ω) ∣ (minpoly E' y).map θ := by
      apply minpoly.dvd
      rw [aeval_def, eval₂_map, hθ, hψ, ← hom_eval₂, ← aeval_def, minpoly.aeval, map_zero]
    exact Separable.of_dvd (Polynomial.Separable.map hy) hdvd
  -- The stabilizer of `t'` fixes `F`.
  have hfix : ∀ σ : isometryGroup v K, σ • ψ t' = ψ t' → σ • ψ y = ψ y := by
    intro σ hσ
    have hσ' : σ ∈ MulAction.stabilizer (isometryGroup v K) (ψ t') := hσ
    rw [hstab] at hσ'
    have ht : σ • ψ t = ψ t := MulAction.mem_stabilizer_iff.1 (Subgroup.mem_inf.1 hσ').1
    have ha : σ • ψ a = ψ a := MulAction.mem_stabilizer_iff.1 (Subgroup.mem_inf.1 hσ').2
    set R1 : F →+* C := (MulSemiringAction.toRingHom (isometryGroup v K) C σ).comp ψ
    have hk' : ∀ c : k, algebraMap k F c ∈ RingHom.eqLocusField R1 ψ := fun c =>
      hK₀ σ _ (hK'K₀ _ (K'.algebraMap_mem c))
    set Fix : IntermediateField k F := (RingHom.eqLocusField R1 ψ).toIntermediateField hk'
    have hle : IntermediateField.adjoin k (insert a (insert t (B : Set F))) ≤ Fix := by
      rw [IntermediateField.adjoin_le_iff]
      rintro z (rfl | rfl | hz)
      · exact ha
      · exact ht
      · exact hK₀ σ _ (hK'K₀ _ (IntermediateField.subset_adjoin k _ hz))
    rw [hgen] at hle
    exact hle (IntermediateField.mem_top (x := y))
  exact mem_of_forall_smul_eq v D hDh (ψ t') (ψ y) ht'D hsepy hfix

end Assembly

/-! ### Theorem 7.3.4, part 3: the Krasner step -/

section Krasner

variable {Ω : Type*} [Field Ω] [IsAlgClosed Ω] (v : Valuation Ω ℝ≥0)

/-- **The Krasner step** (Volume 9, Lemma 3.45.11 of the handbook, in the form that the proof of part 3 of Theorem 7.3.4, which is Theorem 6.6.3, uses). Let `E` be a subfield of the algebraically closed field `Ω`, and let `y ∈ Ω` be separable over `E` and approximated by `E`. Then `y` lies in the henselization `E^h` of `E` in `Ω`. The field `E^h` is henselian, so its automorphisms keep the valuation (Step C), and the dense form of Krasner's lemma applies over `E^h`. -/
theorem mem_henselizationOver_of_isApprox (E : Subfield Ω) {y : Ω} (hsep : IsSeparable E y)
    (hy : IsApprox v (E : Set Ω) y) : y ∈ henselizationOver (F := E) v.valuationSubring := by
  set H := henselizationOver (F := E) v.valuationSubring
  have : HenselianLocalRing (v.valuationSubring.comap (algebraMap H Ω)) :=
    henselianLocalRing_henselizationOver v.valuationSubring
  set L := algebraicClosure H Ω
  have hsepH : IsSeparable H y := hsep.tower_top H
  have hyL : y ∈ L := mem_algebraicClosure_iff'.2 hsepH.isIntegral
  have hx : IsSeparable H (⟨y, hyL⟩ : L) := by
    unfold IsSeparable
    rw [← minpoly.algHom_eq L.val L.val.injective ⟨y, hyL⟩]
    exact hsepH
  have hdense : ∀ w : L, w ≠ 0 → ∃ c : H,
      v.comap (algebraMap L Ω) (⟨y, hyL⟩ - algebraMap H L c) < v.comap (algebraMap L Ω) w := by
    intro w hw
    have hw' : 0 < v (algebraMap L Ω w) :=
      pos_iff_ne_zero.2 ((v.ne_zero_iff).2 ((map_ne_zero (algebraMap L Ω)).2 hw))
    obtain ⟨e, he, hev⟩ := hy _ hw'
    exact ⟨⟨e, H.algebraMap_mem ⟨e, he⟩⟩, hev⟩
  obtain ⟨c, hc⟩ := mem_range_of_valuation_invariant (K := H) (v.comap (algebraMap L Ω))
    (fun σ z => valuation_algEquiv_apply v σ z) hx hdense
  have hc' : (c : Ω) = y := congrArg Subtype.val hc
  rw [← hc']
  exact c.2

end Krasner

section Part3

open T3PrimitiveElement Singularity.Algebra

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {Ω : Type*} [Field Ω] [Algebra F Ω]
  [Algebra k Ω] [IsScalarTower k F Ω]

/-- The image of an element that is separable over a subfield `S` of `F` is separable over each subfield of `Ω` that contains the image of `S`. -/
theorem isSeparable_algebraMap {S : IntermediateField k F} [Algebra.IsSeparable S F]
    (D : Subfield Ω) (hD : (imageField S : Subfield Ω) ≤ D) (y : F) :
    IsSeparable D (algebraMap F Ω y) := by
  have hy : IsSeparable S y := Algebra.IsSeparable.isSeparable S y
  let θ : S →+* D := ((algebraMap F Ω).comp (algebraMap S F)).codRestrict D fun x =>
    hD (algebraMap_mem_imageField x.2)
  have hθ : (algebraMap D Ω).comp θ = (algebraMap F Ω).comp (algebraMap S F) :=
    RingHom.ext fun _ => rfl
  have hdvd : minpoly D (algebraMap F Ω y) ∣ (minpoly S y).map θ := by
    apply minpoly.dvd
    rw [aeval_def, eval₂_map, hθ, ← hom_eval₂, ← aeval_def, minpoly.aeval, map_zero]
  exact Separable.of_dvd (Polynomial.Separable.map hy) hdvd

variable [IsAlgClosed Ω] (v : Valuation Ω ℝ≥0) [Fact (IsSequentiallyComplete v)]
variable {p : ℕ} [Fact p.Prime] [CharP F p] [DecidableEq F] [Algebra.EssFiniteType k F]

/-- **Theorem 7.3.4** (Volume 9 of the handbook, which is Theorem 6.6.3). Use the hypotheses of `Singularity.T3DenseGenerator.exists_finite_forall_isApprox`. Then there is a finite set `Λ ⊆ k` such that for each `λ ∈ k \ Λ` the element `t' = a + λ t` has the properties of parts 1 and 2, and also part 3: the field `F` goes into the henselization `k(B, t')^h` of `k(B, t')` in `Ω`. The map `F → k(B, t')^h` is the map `F → Ω`, so it is the identity on `k(B, t')` and it respects the valuations. Fact (F2) of Section 7.2 enters through `Singularity.T3DenseGenerator.valuation_eq_of_isConjRoot_of_isApprox`. -/
theorem exists_finite_forall_mem_henselizationOver (hk : ∀ c : k, c ≠ 0 → v (algebraMap k Ω c) = 1)
    {B : Finset F} {t : F} (htB : t ∉ B) (hB : IsPBasis k p (insert t B)) (a : F)
    (hgen : IntermediateField.adjoin k (insert a (insert t (B : Set F))) = ⊤)
    (hC : ∀ y : F, algebraMap F Ω y ∈
      fieldClosure v (algebraicClosure (imageField (Ω := Ω) (IntermediateField.adjoin k (B : Set F))) Ω)) :
    ∃ Λ : Set k, Λ.Finite ∧ ∀ l : k, l ∉ Λ →
      IsPBasis k p (insert (a + algebraMap k F l * t) B) ∧
      Algebra.IsSeparable
        (IntermediateField.adjoin k ((insert (a + algebraMap k F l * t) B : Finset F) : Set F)) F ∧
      (∀ y : F, IsApprox v (imageField (Ω := Ω) (IntermediateField.adjoin k
        ((insert (a + algebraMap k F l * t) B : Finset F) : Set F)) : Set Ω) (algebraMap F Ω y)) ∧
      ∀ y : F, algebraMap F Ω y ∈ henselizationOver (F := imageField (Ω := Ω) (IntermediateField.adjoin k
        ((insert (a + algebraMap k F l * t) B : Finset F) : Set F))) v.valuationSubring := by
  obtain ⟨Λ, hΛ, h⟩ := exists_finite_forall_isApprox v hk htB hB a hgen hC
  refine ⟨Λ, hΛ, fun l hl => ?_⟩
  obtain ⟨hpb, hsep, happrox⟩ := h l hl
  refine ⟨hpb, hsep, happrox, fun y => ?_⟩
  have := hsep
  exact mem_henselizationOver_of_isApprox v _ (isSeparable_algebraMap (S := IntermediateField.adjoin k
    ((insert (a + algebraMap k F l * t) B : Finset F) : Set F)) _ le_rfl y) (happrox y)

end Part3

end T3DenseGenerator

end Singularity
