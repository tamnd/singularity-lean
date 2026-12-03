/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T1PropertyM
import Singularity.Valuation.T3RationalExchange
import Singularity.Valuation.T3StepCriterion
import Singularity.Valuation.T3InseparableBase
import Singularity.Valuation.T4RationalField
import Singularity.Valuation.T4ClosureForm
import Singularity.Valuation.T7ClassClosure

/-!
# The step by a `p`-th root when the value group is finitely generated

This file is part of the Lean work on Target T3 (milestone S11, issue #673). It proves the statement (UP_m) of the step by a `p`-th root, `Singularity.StepByPthRootStatement`, for each `m` in the case where the value group is finitely generated. This is Proposition 6.12.1, part 2, of Volume 9 of the handbook in the case `Γ ≅ ℤ ^ m`. Chapter 7 does not restate this proposition. The open case of (UP_m) is the case of a value group that is not finitely generated (Corollary 6.12.2, part 2).

## Main definitions

* `Singularity.StepByPthRootProblemFinite p m`: the statement `Singularity.StepByPthRootProblem p m` for the valuations whose value group is finitely generated.

## Main results

* `Singularity.T3StepFiniteGeneration.exists_dense_of_isT1Data`: the field HR of Target T1. Let `K` be in the setting of Target T1 with rational rank `r`. Then there are `w` and `x_1, ..., x_r` in `K` such that `w, x` are algebraically independent over `k`, the values of `x` are a basis of the value group, and `k(x, w)` is dense in `K`.
* `Singularity.T3StepFiniteGeneration.hasRationalHenselianSubfield_of_isT1Data`: in the same setting `K` has the property HR of Target T3 (`Singularity.T3Assembly.HasRationalHenselianSubfield`).
* `Singularity.T3StepFiniteGeneration.isGoodElement_of_mem_adjoin`: let `ζ` be a rational coordinate system of `F`, let the value group of `F` be finitely generated, and let `g ∈ k(ζ)` not be a `p`-th power. Then `g` is good. The field `F` does not need to be complete.
* `Singularity.T3StepFiniteGeneration.stepByPthRootStatement_of_finite`: (UP_m) for one rational complete field `F` with a finitely generated value group.
* `Singularity.T3StepFiniteGeneration.stepByPthRootProblemFinite_holds`: (UP_m) for each `m` and each such field.

## The proof

The proof follows the proof of Proposition 6.12.1, part 2, in the handbook, but it does not use Theorem 7.4.9 (Theorem 6.11.8) as a whole.

1. Let `ζ` be a rational coordinate system of `F` and let `s` not be a `p`-th power. The field `F` is complete, so `ζ` is a `p`-basis (Lemma 7.4.10, part 1, `Singularity.IsRationalCoordinateSystem.isPBasisFamily`). By Lemma 7.4.10, parts 2 to 4 (Lemma 6.11.9), there are `g₀ ∈ k(ζ)` and an automorphism `φ` of the valued field `F` over `k` with `φ s = g₀` (`Singularity.T3RationalComplete.exists_mem_algEquiv_apply_eq`). An automorphism keeps the good elements (Proposition 7.4.28, part 1, which is Proposition 6.11.11, part 1). So it is sufficient to show that `g₀` is good.
2. Let `K = k(ζ_0 ^ p, ..., ζ_m ^ p, g₀)`. Each `c ∈ k(ζ)` has `c ^ p ∈ k(ζ ^ p)`, because `k` is perfect. So `K` is a function field of transcendence degree `m + 1`, and `K` is dense in `F^p(g₀)`: each element of `F^p(g₀)` is a polynomial in `g₀` with coefficients in `F^p`, and `k(ζ)^p` is dense in `F^p`.
3. The restriction of `v` to `K` has rank 1, residue field `k`, a finitely generated value group (a subgroup of the value group of `F`) and rational rank `m`. So `K` is in the setting of Target T1. The proof of Target T1 (`Singularity.T1PropertyM.exists_support_of_isValueBasis`) gives `w` and `x` with `K ⊆ k(x, w)^h`. Lemma 4.5.1 of the handbook gives that `k(x, w)` is dense in `K` (`Singularity.T2Assembly.finite_separable_dense_of_le_henselization`). This is the step HR(R') of the handbook, with the Chapter 4 route.
4. Density is transitive, so `k(x, w)` is dense in `F^p(g₀)`. The values of `x` are free. So `(w, x)` is a rational coordinate system of `F^p(g₀)`, and `g₀` is good.

## The scope

* The statement `Singularity.StepByPthRootProblemFinite p m` adds one hypothesis to `Singularity.StepByPthRootProblem p m`: the value group of `v` is finitely generated. The handbook writes this case as `Γ ≅ ℤ ^ m`, or `dim Γ/pΓ = m`.
* (UP_m) for a value group that is not finitely generated is open for `m ≥ 3`. This file does not prove it, and Target T3 is not proved here.
* The file does not prove Theorem 7.4.9 (Theorem 6.11.8). Step 3 only needs the density of `k(x, w)` in `K`.
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it.

## References

* The handbook, Volume 9, Section 7.4: Lemma 7.4.10 (parts 1 to 4) and Proposition 7.4.28, part 1. Section 6.11 and Section 6.12: Lemma 6.11.9, Proposition 6.11.11, part 1, and Proposition 6.12.1, part 2.
* The handbook, Volume 9, Section 4.5: Lemma 4.5.1, and Part 4, the proof of Target T1.
-/

open scoped NNReal

open IntermediateField

universe u

namespace Singularity

namespace T3StepFiniteGeneration

open T1DescentAssembly T2Assembly T3Assembly T3RationalComplete T3StepCriterion

/-! ### HR in the setting of Target T1 -/

section HR

variable {p r : ℕ} [hp : Fact p.Prime] {k K : Type u} [Field k] [IsAlgClosed k] [CharP k p]
  [Field K] [Algebra k K] {V : ValuationSubring K} [Algebra k V] [IsScalarTower k V K]

/-- **A dense rational subfield in the setting of Target T1.** Volume 9, Theorem 7.4.2, part 1 (Theorem 6.11.2, part 1), of the handbook, with the Chapter 4 route for HR. Let `K` be in the setting of Target T1 with rational rank `r`. Then there are `w` and `x_1, ..., x_r` in `K` such that `w, x` are algebraically independent over `k`, the values of `x` are a basis of the value group, and `k(x, w)` is dense in `K`. The proof is the proof of `Singularity.T1PropertyM.propertyMDefectOneFinitelyGenerated_holds` up to Lemma 4.5.1. -/
theorem exists_dense_of_isT1Data (hT : IsT1Data r k K V) :
    ∃ (w : K) (x : Fin r → K), AlgebraicIndependent k (fun o : Option (Fin r) => o.elim w x) ∧
      IsValueBasis V x ∧ DenseSubfield V.valuation (adjoin k (insert w (Set.range x))).toSubfield := by
  obtain ⟨W, hW⟩ := Singularity.ValuationSubring.exists_comap_eq (L := AlgebraicClosure K) V
  have hS : IsT2Setting r k K (AlgebraicClosure K) V W :=
    ⟨⟨hT.isFunctionField, hT.trdeg, hT.ringKrullDim_eq, hT.residue_surjective,
      hT.rationalRank_eq⟩, hW⟩
  have hS₁ : IsT1Setting r k K (AlgebraicClosure K) V W := ⟨hT, hW⟩
  have := hT.finite
  obtain ⟨g, x, hM, hx⟩ := exists_isMonomialData_isValueBasis V hT.rationalRank_eq p
  obtain ⟨φ, hφ⟩ :=
    T2MonomialSection.monomialSection_holds p r k K (AlgebraicClosure K) V W hS g x hM
  obtain ⟨w, -, -, hind, hle, -⟩ :=
    T1PropertyM.exists_support_of_isValueBasis (T1PropertyM.descentHypotheses_holds p r) hS₁ hx
      hM hφ
  obtain ⟨-, -, hden⟩ := finite_separable_dense_of_le_henselization hW hT.isFunctionField hle
    (fun _ _ hz hy => exists_valuation_sub_lt hS _ hz hy)
  exact ⟨w, x, hind, hx, hden⟩

/-- **HR in the setting of Target T1.** Volume 9, Theorem 4.1.1 of the handbook, in the form of Theorem 7.4.9, part 1 (Theorem 6.11.8, part 1). Let `K` be in the setting of Target T1 with rational rank `r`, and let `W` be a valuation subring of the algebraic closure of `K` with `W ∩ K = V`. Then `K` has the property HR of Target T3 (`Singularity.T3Assembly.HasRationalHenselianSubfield`). -/
theorem hasRationalHenselianSubfield_of_isT1Data (hT : IsT1Data r k K V)
    {W : ValuationSubring (AlgebraicClosure K)} (hW : W.comap (algebraMap K (AlgebraicClosure K)) = V) :
    HasRationalHenselianSubfield r k K V W := by
  have hS : IsT2Setting r k K (AlgebraicClosure K) V W :=
    ⟨⟨hT.isFunctionField, hT.trdeg, hT.ringKrullDim_eq, hT.residue_surjective,
      hT.rationalRank_eq⟩, hW⟩
  have hS₁ : IsT1Setting r k K (AlgebraicClosure K) V W := ⟨hT, hW⟩
  have := hT.finite
  obtain ⟨g, x, hM, hx⟩ := exists_isMonomialData_isValueBasis V hT.rationalRank_eq p
  obtain ⟨φ, hφ⟩ :=
    T2MonomialSection.monomialSection_holds p r k K (AlgebraicClosure K) V W hS g x hM
  obtain ⟨w, -, -, -, hle, -⟩ :=
    T1PropertyM.exists_support_of_isValueBasis (T1PropertyM.descentHypotheses_holds p r) hS₁ hx
      hM hφ
  exact ⟨x, w, hx.ne_zero, hx.independent, hle⟩

end HR

/-! ### The restriction of the valuation to a subfield -/

section Restriction

variable {k F : Type*} [Field k] [Field F] [Algebra k F] (v : Valuation F ℝ≥0)

/-- **The valuation subring of a subfield.** For an intermediate field `K` of `F/k`, the valuation subring of `K` of the restriction of `v`. -/
abbrev restrictSubring (K : IntermediateField k F) : ValuationSubring K :=
  v.valuationSubring.comap (algebraMap K F)

variable {v}

/-- The strict order of the values of the restriction is the order of the values of `v`. -/
theorem restrictSubring_lt_iff {K : IntermediateField k F} (a b : K) :
    (restrictSubring v K).valuation a < (restrictSubring v K).valuation b ↔ v a < v b :=
  (T4RationalField.valuation_comap_lt_iff a b).trans
    (Valuation.isEquiv_valuation_valuationSubring v).lt_iff_lt.symm

/-- The values of the restriction are equal if and only if the values of `v` are equal. -/
theorem restrictSubring_eq_iff {K : IntermediateField k F} (a b : K) :
    (restrictSubring v K).valuation a = (restrictSubring v K).valuation b ↔ v a = v b :=
  (T4RationalField.valuation_comap_eq_iff a b).trans
    (Valuation.isEquiv_valuation_valuationSubring v).val_eq.symm

/-- **The restriction has rank 1.** If some `q ∈ K` has `0 < v q < 1`, then the valuation ring of the restriction of `v` to `K` has dimension one. The values are in `ℝ≥0`, so the powers of a value less than `1` go to `0`. -/
theorem ringKrullDim_restrictSubring {K : IntermediateField k F} {q : K} (hq0 : q ≠ 0)
    (hq1 : v q < 1) : ringKrullDim (restrictSubring v K) = 1 := by
  refine T4ClosureForm.ringKrullDim_eq_one_of_forall_pow_lt _ (fun e y he hy => ?_) hq0 ?_
  · rw [← map_one (restrictSubring v K).valuation, restrictSubring_lt_iff, OneMemClass.coe_one,
      map_one] at he
    have hy' : 0 < v (y : F) := by
      rw [pos_iff_ne_zero, Valuation.ne_zero_iff]
      exact_mod_cast hy
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hy' he
    refine ⟨n, ?_⟩
    rw [← map_pow, restrictSubring_lt_iff, IntermediateField.coe_pow, map_pow]
    exact hn
  · rw [← map_one (restrictSubring v K).valuation, restrictSubring_lt_iff, OneMemClass.coe_one,
      map_one]
    exact hq1

/-- **The residue field of the restriction is `k`.** If each element of value `1` of `F` is close to an element of `k`, then the same holds in `K`, and the residue field of the restriction of `v` to `K` is `k`. -/
theorem residue_surjective_restrictSubring {K : IntermediateField k F}
    [Algebra k (restrictSubring v K)] [IsScalarTower k (restrictSubring v K) K]
    (hres : ∀ x : F, v x = 1 → ∃ c : k, v (x - algebraMap k F c) < 1) :
    Function.Surjective (algebraMap k (IsLocalRing.ResidueField (restrictSubring v K))) := by
  refine T4PBasis.algebraMap_residueField_surjective_of_forall fun y hy => ?_
  rw [← map_one (restrictSubring v K).valuation, restrictSubring_eq_iff, OneMemClass.coe_one,
    map_one] at hy
  obtain ⟨c, hc⟩ := hres y hy
  refine ⟨c, ?_⟩
  rw [← map_one (restrictSubring v K).valuation, restrictSubring_lt_iff, OneMemClass.coe_one,
    map_one, AddSubgroupClass.coe_sub, IntermediateField.coe_algebraMap_apply]
  exact hc

/-- **The value of a Laurent monomial.** For elements `x` of `K`, the value of the Laurent monomial `x ^ a` is the product of the powers `v (x i) ^ a i`. -/
theorem valuation_coe_laurentMonomial {K : IntermediateField k F} {n : ℕ} (x : Fin n → K)
    (a : Fin n → ℤ) : v ((laurentMonomial x a : K) : F) = ∏ i, v (x i : F) ^ a i := by
  change v (algebraMap K F (∏ i, x i ^ a i)) = _
  rw [map_prod, map_prod]
  exact Finset.prod_congr rfl fun i _ => by rw [map_zpow₀, map_zpow₀]; try rfl

/-- **The free values in `K`.** The values of elements `x` of `K` are free for the restriction of `v` if and only if `∏ v (x i) ^ a i = 1` only for `a = 0`. -/
theorem hasFreeValues_restrictSubring_iff {K : IntermediateField k F} {n : ℕ} (x : Fin n → K) :
    HasFreeValues (restrictSubring v K) x ↔
      ∀ a : Fin n → ℤ, ∏ i, v (x i : F) ^ a i = 1 → a = 0 := by
  have h : ∀ a : Fin n → ℤ, (restrictSubring v K).valuation (laurentMonomial x a) = 1 ↔
      ∏ i, v (x i : F) ^ a i = 1 := fun a => by
    rw [← map_one (restrictSubring v K).valuation, restrictSubring_eq_iff, OneMemClass.coe_one,
      map_one, valuation_coe_laurentMonomial]
  exact ⟨fun H a ha => H a ((h a).mpr ha), fun H a ha => H a ((h a).mp ha)⟩

/-- **The rational rank of the restriction.** Let the values of `x_1, ..., x_n ∈ K` be free, and let each value of `K` have a positive power that is the value of a Laurent monomial in `x`. Then the rational rank of the restriction of `v` to `K` is `n`. -/
theorem rationalRank_restrictSubring {K : IntermediateField k F} {n : ℕ} {x : Fin n → K}
    (hx0 : ∀ i, x i ≠ 0) (hfree : ∀ a : Fin n → ℤ, ∏ i, v (x i : F) ^ a i = 1 → a = 0)
    (htor : ∀ y : K, y ≠ 0 → ∃ e : ℕ, 0 < e ∧ ∃ a : Fin n → ℤ,
      v (y : F) ^ e = ∏ i, v (x i : F) ^ a i) :
    rationalRank (restrictSubring v K) = n := by
  set V := restrictSubring v K
  set s : Fin n → Additive V.ValueGroupˣ :=
    fun i => T3InseparableBase.addValue V (Units.mk0 (x i) (hx0 i))
  have hs : LinearIndependent ℤ s :=
    (T3InseparableBase.hasFreeValues_iff' hx0).mp ((hasFreeValues_restrictSubring_iff x).mpr hfree)
  -- the values agree when the values of `v` agree
  have hval : ∀ u w : Kˣ, v (u : F) = v (w : F) →
      T3InseparableBase.addValue V u = T3InseparableBase.addValue V w := by
    intro u w h
    apply Additive.toMul.injective
    apply Units.ext
    simpa [T3InseparableBase.addValue] using (restrictSubring_eq_iff (u : K) w).mpr h
  have hle : Module.rank ℤ (Additive V.ValueGroupˣ) ≤ n := by
    refine T3InseparableBase.rank_le_of_forall_smul_mem s fun g => ?_
    obtain ⟨u, rfl⟩ := T3InseparableBase.addValue_surjective (V := V) g
    obtain ⟨e, he, a, ha⟩ := htor u u.ne_zero
    refine ⟨e, by exact_mod_cast he.ne', ?_⟩
    have hmon : (e : ℤ) • T3InseparableBase.addValue V u =
        ∑ i, a i • s i := by
      have h1 : T3InseparableBase.addValue V (u ^ (e : ℤ)) =
          T3InseparableBase.addValue V (∏ i, Units.mk0 (x i) (hx0 i) ^ a i) := by
        refine hval _ _ ?_
        push_cast
        rw [map_zpow₀, zpow_natCast, ha, map_prod]
        exact Finset.prod_congr rfl fun i _ => by rw [map_zpow₀]
      rw [← T3InseparableBase.addValue_zpow, h1]
      simp [s, T3InseparableBase.addValue, map_prod, ofMul_prod]
    rw [hmon]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hge : (n : Cardinal) ≤ Module.rank ℤ (Additive V.ValueGroupˣ) := by
    have := hs.cardinal_le_rank
    rwa [Cardinal.mk_fin] at this
  rw [rationalRank_eq_rank_int]
  exact le_antisymm hle hge

open scoped algebraAdjoinAdjoin in
/-- **The transcendence degree of a purely inseparable extension of a rational field.** Let `y_1, ..., y_n ∈ K` be algebraically independent over `k`, and let `z ^ p ∈ k(y)` for each `z ∈ K`. Then `trdeg_k K = n`. -/
theorem trdeg_eq_of_pow_mem {p : ℕ} [hp : Fact p.Prime] {K : IntermediateField k F} {n : ℕ}
    {y : Fin n → K} (hy : AlgebraicIndependent k y)
    (h : ∀ z : K, z ^ p ∈ IntermediateField.adjoin k (Set.range y)) :
    Algebra.trdeg k K = n := by
  have halg : Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range y)) K :=
    ⟨fun z => IsAlgebraic.of_pow hp.out.pos
      (isAlgebraic_algebraMap (R := IntermediateField.adjoin k (Set.range y)) (A := K)
        ⟨z ^ p, h z⟩)⟩
  have hb : IsTranscendenceBasis k y :=
    hy.isTranscendenceBasis_iff_isAlgebraic.mpr (IntermediateField.isAlgebraic_adjoin_iff_top.mp halg)
  have h' := hb.lift_cardinalMk_eq_trdeg
  rw [Cardinal.mk_fin, Cardinal.lift_natCast] at h'
  exact Cardinal.lift_eq_nat_iff.mp h'.symm

end Restriction

/-! ### Density -/

section Density

variable {F : Type*} [Field F] {v : Valuation F ℝ≥0}

/-- **Limits of limits.** If each element of `K` is a limit of elements of `L`, then each limit of elements of `K` is a limit of elements of `L`. -/
theorem approxSubfield_le {K L : Subfield F} (h : K ≤ approxSubfield v L) :
    approxSubfield v K ≤ approxSubfield v L := by
  intro z hz
  refine mem_approxSubfield.mpr fun y hy => ?_
  obtain ⟨c, hc, hzc⟩ := mem_approxSubfield.mp hz y hy
  obtain ⟨d, hd, hcd⟩ := mem_approxSubfield.mp (h hc) y hy
  refine ⟨d, hd, ?_⟩
  have hsplit : z - d = (z - c) + (c - d) := by ring
  rw [hsplit]
  exact Valuation.map_add_lt v hzc hcd

end Density

/-! ### The `p`-th powers of `k(ζ)` -/

section Frobenius

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {p : ℕ} [hp : Fact p.Prime] [CharP F p]
  [PerfectRing k p]

/-- **The `p`-th powers of `k(ζ)`.** Let `k` be perfect. For `c ∈ k(ζ)`, the element `c ^ p` is in `k(ζ ^ p)`. This is the argument of `Singularity.T3StepCriterion.isGoodElement_coordinate`. -/
theorem pow_mem_adjoin_pow {ι : Type*} (ζ : ι → F) {c : F}
    (hc : c ∈ IntermediateField.adjoin k (Set.range ζ)) :
    c ^ p ∈ IntermediateField.adjoin k (Set.range fun i => ζ i ^ p) := by
  have hφ : ∀ c : k, frobenius F p (algebraMap k F c) =
      algebraMap k F ((frobeniusEquiv k p : k →+* k) c) := by
    intro c
    change frobenius F p (algebraMap k F c) = algebraMap k F (frobenius k p c)
    rw [frobenius_def, frobenius_def, map_pow]
  have hmap := adjoin_toSubfield_map (frobenius F p) (frobeniusEquiv k p : k →+* k)
    (frobeniusEquiv k p).surjective hφ ζ
  have hfun : (frobenius F p ∘ ζ) = fun i => ζ i ^ p := funext fun i => frobenius_def p (ζ i)
  have hc' : c ^ p ∈ (IntermediateField.adjoin k (Set.range ζ)).toSubfield.map (frobenius F p) :=
    Subfield.mem_map.mpr ⟨c, hc, frobenius_def p c⟩
  rw [hmap, hfun] at hc'
  exact hc'

end Frobenius

/-! ### The elements of `k(ζ)` are good -/

section Good

variable {p : ℕ} [hp : Fact p.Prime] {k F : Type u} [Field k] [IsAlgClosed k] [CharP k p]
  [Field F] [Algebra k F] {v : Valuation F ℝ≥0}

/-- **An element of value less than `1` in `k(ζ ^ p)`.** -/
theorem exists_valuation_lt_one {m : ℕ} {ζ : Fin (m + 1) → F} (hm : 0 < m)
    (hζ : IsRationalCoordinateSystem k v ⊤ ζ) (K : IntermediateField k F)
    (hK : ∀ i, ζ i ^ p ∈ K) : ∃ q : K, q ≠ 0 ∧ v (q : F) < 1 := by
  set i₀ : Fin m := ⟨0, hm⟩
  have h0 : v (ζ i₀.succ) ≠ 0 := hζ.2.2.1 i₀
  have h1 : v (ζ i₀.succ) ≠ 1 := fun h => by
    have := hζ.2.2.2.1 (Pi.single i₀ 1) (by
      rw [Finset.prod_eq_single i₀ (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zpow_zero])
        (fun h => absurd (Finset.mem_univ i₀) h), Pi.single_eq_same, zpow_one, h])
    have h' := congrFun this i₀
    simp at h'
  have hq0 : (⟨ζ i₀.succ ^ p, hK _⟩ : K) ≠ 0 := fun h => by
    have h' := congrArg Subtype.val h
    simp only [ZeroMemClass.coe_zero] at h'
    exact h0 ((Valuation.zero_iff v).mpr (pow_eq_zero_iff hp.out.ne_zero |>.mp h'))
  rcases lt_or_gt_of_ne h1 with hlt | hgt
  · refine ⟨⟨ζ i₀.succ ^ p, hK _⟩, hq0, ?_⟩
    show v (ζ i₀.succ ^ p) < 1
    rw [map_pow]
    exact pow_lt_one₀ (zero_le _) hlt hp.out.ne_zero
  · refine ⟨(⟨ζ i₀.succ ^ p, hK _⟩ : K)⁻¹, inv_ne_zero hq0, ?_⟩
    show v ((ζ i₀.succ ^ p)⁻¹) < 1
    rw [map_inv₀, map_pow]
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ hgt hp.out.ne_zero)

/-- **The elements of `k(ζ)` are good** (Volume 9, Proposition 6.12.1, part 2, of the handbook, the case `Γ ≅ ℤ ^ m`). Let `ζ` be a rational coordinate system of `F` such that each value has a positive power that is the value of a Laurent monomial in `ζ_1, ..., ζ_m`. Let the residue field be `k`, and let the value group of `F` be finitely generated. Then each `g ∈ k(ζ)` that is not a `p`-th power is good. The field `F` does not need to be complete. -/
theorem isGoodElement_of_mem_adjoin {m : ℕ} {ζ : Fin (m + 1) → F} (hm : 0 < m)
    (hk : ∀ c : k, c ≠ 0 → v (algebraMap k F c) = 1)
    (hres : ∀ x : F, v x = 1 → ∃ c : k, v (x - algebraMap k F c) < 1)
    (hζ : IsRationalCoordinateSystem k v ⊤ ζ)
    (htor : ∀ x : F, x ≠ 0 → ∃ n : ℕ, 0 < n ∧ ∃ a : Fin m → ℤ, v x ^ n = ∏ i, v (ζ i.succ) ^ a i)
    (hfin : Module.Finite ℤ (Additive v.valuationSubring.ValueGroupˣ))
    {g : F} (hg : g ∈ IntermediateField.adjoin k (Set.range ζ)) (hgp : ∀ b : F, b ^ p ≠ g) :
    IsGoodElement k v p m g := by
  have : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
  set R := IntermediateField.adjoin k (Set.range ζ) with hR_def
  set ζp : Fin (m + 1) → F := fun i => ζ i ^ p with hζp_def
  set K : IntermediateField k F := IntermediateField.adjoin k (insert g (Set.range ζp)) with hK_def
  set E := pthPowerAdjoin p g with hE_def
  have hζpK : ∀ i, ζ i ^ p ∈ K := fun i =>
    IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  have hgK : g ∈ K := IntermediateField.subset_adjoin k _ (Set.mem_insert _ _)
  -- `K ⊆ k(ζ)`, so each `z ∈ K` has `z ^ p ∈ k(ζ ^ p)`
  have hKR : K ≤ R := by
    refine IntermediateField.adjoin_le_iff.mpr (Set.insert_subset_iff.mpr ⟨hg, ?_⟩)
    rintro _ ⟨i, rfl⟩
    exact R.pow_mem (IntermediateField.subset_adjoin k _ ⟨i, rfl⟩) p
  have hpowK : ∀ c ∈ R, c ^ p ∈ IntermediateField.adjoin k (Set.range ζp) :=
    fun c hc => pow_mem_adjoin_pow ζ hc
  have hζpK' : IntermediateField.adjoin k (Set.range ζp) ≤ K :=
    IntermediateField.adjoin_mono _ _ _ (Set.subset_insert _ _)
  -- `K ⊆ F^p(g)`
  have hKE : K.toSubfield ≤ E := by
    rw [hK_def, IntermediateField.adjoin_toSubfield]
    refine Subfield.closure_le.mpr (Set.union_subset ?_ (Set.insert_subset_iff.mpr ⟨?_, ?_⟩))
    · rintro _ ⟨c, rfl⟩
      rw [← frobeniusEquiv_symm_pow_p k p c, map_pow]
      exact pow_mem_pthPowerAdjoin p _ _
    · exact self_mem_pthPowerAdjoin p g
    · rintro _ ⟨i, rfl⟩
      exact pow_mem_pthPowerAdjoin p _ _
  -- `K` is dense in `F^p(g)`
  have hdenseR : ∀ z y : F, y ≠ 0 → ∃ c ∈ R.toSubfield, v (z - c) < v y := by
    intro z y hy
    obtain ⟨c, hc, h⟩ := hζ.2.2.2.2 ⟨z, trivial⟩ ⟨y, trivial⟩
      (fun h0 => hy (congrArg Subtype.val h0))
    exact ⟨(c : F), hc, h⟩
  have hEK : E ≤ approxSubfield v K.toSubfield :=
    pthPowerAdjoin_le (le_approxSubfield v _ hgK)
      (pow_mem_approxSubfield hdenseR fun c hc => hζpK' (hpowK c hc))
  -- the valuation ring of `K`
  set V := restrictSubring v K with hV_def
  have hkV : ∀ c : k, algebraMap k K c ∈ V := by
    intro c
    change v (algebraMap K F (algebraMap k K c)) ≤ 1
    rw [← IsScalarTower.algebraMap_apply]
    by_cases hc : c = 0
    · rw [hc, map_zero, map_zero]
      exact zero_le_one
    · exact (hk c hc).le
  let : Algebra k V := ((algebraMap k K).codRestrict V hkV).toAlgebra
  have : IsScalarTower k V K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  -- the elements `ζ_i ^ p` of `K`
  set y : Fin (m + 1) → K := fun i => ⟨ζ i ^ p, hζpK i⟩ with hy_def
  set x : Fin m → K := fun i => y i.succ with hx_def
  have hζpind : AlgebraicIndependent k ζp := by
    have hfun : ζp = fun i => Polynomial.aeval (ζ i) ((Polynomial.X : Polynomial k) ^ p) :=
      funext fun i => by rw [map_pow, Polynomial.aeval_X]
    rw [hfun]
    exact hζ.2.1.polynomial_aeval_of_transcendental
      (fun i => (Polynomial.transcendental_X k).pow hp.out.pos)
  have hyind : AlgebraicIndependent k y :=
    AlgebraicIndependent.of_comp K.val (by exact hζpind)
  have hx0 : ∀ i, x i ≠ 0 := fun i h => by
    have h' := congrArg Subtype.val h
    simp only [hx_def, hy_def, ZeroMemClass.coe_zero] at h'
    exact hζ.2.2.1 i ((Valuation.zero_iff v).mpr (pow_eq_zero_iff hp.out.ne_zero |>.mp h'))
  have hxval : ∀ i, v (x i : F) = v (ζ i.succ) ^ p := fun i => map_pow v _ _
  have hxfree : ∀ a : Fin m → ℤ, ∏ i, v (x i : F) ^ a i = 1 → a = 0 := by
    intro a ha
    have h := hζ.2.2.2.1 (fun i => (p : ℤ) * a i) (by
      rw [← ha]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [hxval, ← zpow_natCast, ← zpow_mul])
    funext i
    have hi := congrFun h i
    simp only [Pi.zero_apply] at hi ⊢
    exact (mul_eq_zero.mp hi).resolve_left (by exact_mod_cast hp.out.ne_zero)
  obtain ⟨q, hq0, hq1⟩ := exists_valuation_lt_one hm hζ K hζpK
  -- `K` is in the setting of Target T1
  have hT : IsT1Data m k K V := by
    refine ⟨?_, ?_, ringKrullDim_restrictSubring hq0 hq1, residue_surjective_restrictSubring hres,
      T7ClassClosure.module_finite_valueGroup_comap _ _ hfin, ?_⟩
    · exact T4RationalField.isFunctionField g ζp
    · refine trdeg_eq_of_pow_mem (p := p) hyind fun z => ?_
      have hz : (z : F) ^ p ∈ IntermediateField.adjoin k (Set.range ζp) := hpowK _ (hKR z.2)
      have hmap : (IntermediateField.adjoin k (Set.range y)).map K.val =
          IntermediateField.adjoin k (Set.range ζp) := by
        rw [IntermediateField.adjoin_map, ← Set.range_comp]
        rfl
      rw [← hmap] at hz
      obtain ⟨w, hw, hwz⟩ := IntermediateField.mem_map.mp hz
      have : w = z ^ p := Subtype.ext hwz
      rwa [← this]
    · refine rationalRank_restrictSubring hx0 hxfree fun z hz => ?_
      have hz' : (z : F) ≠ 0 := fun h => hz (Subtype.ext h)
      obtain ⟨e, he, a, ha⟩ := htor z hz'
      refine ⟨e * p, Nat.mul_pos he hp.out.pos, a, ?_⟩
      rw [pow_mul, ha, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [hxval, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
  -- HR for `K`
  obtain ⟨w, x', hind, hx', hden⟩ := exists_dense_of_isT1Data (p := p) hT
  set ζ' : Fin (m + 1) → F := Fin.cons (w : F) (fun i => (x' i : F)) with hζ'_def
  set L := (IntermediateField.adjoin k (Set.range ζ')).toSubfield with hL_def
  have hrange : (K.val : K → F) '' insert w (Set.range x') = Set.range ζ' := by
    rw [Set.image_insert_eq, ← Set.range_comp, hζ'_def, Fin.range_cons]
    rfl
  have hmapL : (IntermediateField.adjoin k (insert w (Set.range x'))).map K.val =
      IntermediateField.adjoin k (Set.range ζ') := by
    rw [IntermediateField.adjoin_map, hrange]
  have hLK : IntermediateField.adjoin k (Set.range ζ') ≤ K := by
    rw [← hmapL]
    intro z hz
    obtain ⟨c, -, rfl⟩ := IntermediateField.mem_map.mp hz
    exact c.2
  have hLE : L ≤ E := fun z hz => hKE (hLK hz)
  -- `k(x, w)` is dense in `F^p(g)`
  have hKL : K.toSubfield ≤ approxSubfield v L := by
    intro z hz
    refine mem_approxSubfield.mpr fun t ht => ?_
    have hvt : 0 < v t := by
      rw [pos_iff_ne_zero, Valuation.ne_zero_iff]
      exact ht
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hvt hq1
    obtain ⟨c, hc, hzc⟩ := hden ⟨z, hz⟩ (q ^ n) (pow_ne_zero n hq0)
    rw [restrictSubring_lt_iff, IntermediateField.coe_pow, map_pow] at hzc
    refine ⟨c, ?_, hzc.trans hn⟩
    rw [hL_def, IntermediateField.mem_toSubfield, ← hmapL]
    exact IntermediateField.mem_map.mpr ⟨c, hc, rfl⟩
  have hEL : E ≤ approxSubfield v L := hEK.trans (approxSubfield_le hKL)
  -- the rational coordinate system `(w, x)` of `F^p(g)`
  refine ⟨hgp, ζ', hLE, ?_, ?_, ?_, denseSubfield_of_le_approxSubfield hLE hEL⟩
  · have hcomp : ζ' = (K.val ∘ fun o : Option (Fin m) => o.elim w x') ∘ finSuccEquiv m := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [hζ'_def, finSuccEquiv_zero]
      · simp [hζ'_def, finSuccEquiv_succ]
    rw [hcomp]
    exact (hind.map' K.val.injective).comp _ (finSuccEquiv m).injective
  · intro i
    simp only [hζ'_def, Fin.cons_succ]
    exact (Valuation.ne_zero_iff v).mpr fun h => hx'.ne_zero i (Subtype.ext h)
  · intro a ha
    refine (hasFreeValues_restrictSubring_iff x').mp hx'.independent a ?_
    simpa [hζ'_def] using ha

end Good

/-! ### The step by a `p`-th root -/

section Step

variable {p : ℕ} {k F : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
  {v : Valuation F ℝ≥0}

/-- **Sequential completeness gives completeness.** Let `v` be a valuation of rank one with values in `ℝ≥0`. If each Cauchy sequence for `v` has a limit, then `F` is complete for the uniform structure of `v`. -/
theorem completeSpace_of_isSequentiallyComplete [Valued F ℝ≥0]
    [(Valued.v : Valuation F ℝ≥0).IsNontrivial] (h : IsSequentiallyComplete (Valued.v : Valuation F ℝ≥0)) : CompleteSpace F := by
  let := T3CompletionDegree.rankOne (Valued.v : Valuation F ℝ≥0)
  let := Valued.toNormedField F ℝ≥0
  refine Metric.complete_of_cauchySeq_tendsto fun a ha => ?_
  obtain ⟨x, hx⟩ := h a fun ε hε => by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp ha (ε : ℝ) (by exact_mod_cast hε)
    refine ⟨N, fun i j hi hj => ?_⟩
    have h' := hN i hi j hj
    rw [dist_eq_norm, T3CompletionDegree.norm_eq] at h'
    exact_mod_cast h'
  refine ⟨x, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := hx (Real.toNNReal ε) (Real.toNNReal_pos.mpr hε)
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm, T3CompletionDegree.norm_eq]
  exact Real.lt_toNNReal_iff_coe_lt.mp (hN n hn)

/-- **(UP_m) when the value group is finitely generated** (Volume 9, Proposition 6.12.1, part 2, of the handbook, the case `Γ ≅ ℤ ^ m`). Let `F` be a rational complete field of rational rank `m` in the analytic regime, and let the value group of `v` be finitely generated. Then each element of `F` that is not a `p`-th power is good. By Lemma 7.4.10 (Lemma 6.11.9) an automorphism of the valued field maps `s` into `k(ζ)`, and `isGoodElement_of_mem_adjoin` applies. -/
theorem stepByPthRootStatement_of_finite [hp : Fact p.Prime] {m : ℕ}
    (hfin : Module.Finite ℤ (Additive v.valuationSubring.ValueGroupˣ)) :
    StepByPthRootStatement k p v m := by
  intro hRC hdeg s hs
  obtain ⟨hk, ⟨x₀, hx₀0, hx₀1⟩, hcomp, hres, ζ, hζ, htor⟩ := hRC
  have : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
  letI : Valued F ℝ≥0 := Valued.mk' v
  have : (Valued.v : Valuation F ℝ≥0).IsNontrivial := ⟨⟨x₀, hx₀0, hx₀1⟩⟩
  have : CompleteSpace F := completeSpace_of_isSequentiallyComplete hcomp
  -- `m ≥ 1`, since the valuation is not trivial
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0
      obtain ⟨n, hn, a, ha⟩ := htor x₀ ((Valuation.ne_zero_iff v).mp hx₀0)
      rw [Finset.univ_eq_empty, Finset.prod_empty] at ha
      exact absurd ((pow_eq_one_iff_of_ne_zero hn.ne').mp ha) hx₀1
    · exact h0
  have hpb : IsPBasisFamily p ζ := hζ.isPBasisFamily k hdeg
  have hs' : s ∉ pthPowers F p := fun h => by
    obtain ⟨b, hb⟩ := exists_pow_eq_of_mem_pthPowers h
    exact hs b hb
  obtain ⟨j, hj⟩ := hpb.exists_not_mem_adjoin hs'
  have hdenseR : DenseSubfield (Valued.v : Valuation F ℝ≥0)
      (IntermediateField.adjoin k (Set.range ζ)).toSubfield := fun z y hy => by
    obtain ⟨c, hc, h⟩ := hζ.2.2.2.2 ⟨z, trivial⟩ ⟨y, trivial⟩
      (fun h0 => hy (congrArg Subtype.val h0))
    exact ⟨(c : F), hc, h⟩
  obtain ⟨g₀, hg₀, -, hg₀p, φ, hφ, hφv, -, -⟩ := exists_mem_algEquiv_apply_eq k hpb hj hdenseR
  have hgood : IsGoodElement k v p m g₀ :=
    isGoodElement_of_mem_adjoin hm hk hres hζ htor hfin hg₀
      (fun b hb => hg₀p (hb ▸ pow_mem_pthPowers p b))
  rw [← hφ] at hgood
  exact (isGoodElement_algEquiv_iff φ hφv s).mp hgood

end Step

end T3StepFiniteGeneration

variable (p m : ℕ) in
/-- **(UP_m) for a finitely generated value group.** The statement `Singularity.StepByPthRootProblem p m` for the valuations whose value group is finitely generated: for a prime `p`, each algebraically closed field `k` of characteristic `p`, and each field `F` over `k` with a valuation `v` with values in `ℝ≥0` whose value group is finitely generated, the statement (UP_m) holds for `(F, v)`. This is the case `Γ ≅ ℤ ^ m` of Proposition 6.12.1, part 2, of Volume 9 of the handbook. -/
def StepByPthRootProblemFinite : Prop :=
  p.Prime → ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    (v : Valuation F ℝ≥0), Module.Finite ℤ (Additive v.valuationSubring.ValueGroupˣ) →
      StepByPthRootStatement k p v m

namespace T3StepFiniteGeneration

/-- **(UP_m) holds when the value group is finitely generated.** For each `p` and each `m`, the statement `Singularity.StepByPthRootProblemFinite p m` holds. -/
theorem stepByPthRootProblemFinite_holds (p m : ℕ) : StepByPthRootProblemFinite.{u} p m := by
  intro hp k F _ _ _ _ _ v hfin
  have : Fact p.Prime := ⟨hp⟩
  exact stepByPthRootStatement_of_finite hfin

end T3StepFiniteGeneration

end Singularity
