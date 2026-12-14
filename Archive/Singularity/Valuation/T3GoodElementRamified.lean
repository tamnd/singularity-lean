/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T1PropertyM
import Singularity.Valuation.T3RationalSetting
import Singularity.Valuation.T3StepCompletion
import Singularity.Valuation.T7GoodRing

/-!
# A ramified step by a `p`-th root gives a good element

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box B7.2 of the proof tree. It proves Proposition 7.4.28, part 5, of Volume 9 of the handbook (Proposition 6.11.11, part 5), and Theorem 7.4.27, part 3 (Theorem 6.11.10, part 3). The proofs use Proposition 3.50.7, Lemma 3.50.10 and Theorem 7.4.9, part 1.

## Main results

* `Singularity.T3GoodElementRamified.hasRationalHenselianSubfield_of_hasPropertyM`: Proposition 3.50.7 of the handbook, the step from part 1 to part 3. In the setting of Target T2, the property M gives HR.
* `Singularity.T3GoodElementRamified.hasPropertyM_iff_hasRationalHenselianSubfield`: Proposition 3.50.7, parts 1 and 3. With the hypothesis `Singularity.T3Assembly.RationalM`, the property M and HR are equivalent in the setting of Target T2.
* `Singularity.T3GoodElementRamified.isGoodElement_of_hasRationalHenselianSubfield`: Theorem 7.4.9, part 1, for the field `R(g₀^{1/p})` of Lemma 7.4.10, part 4. If HR holds for `R(g₀^{1/p})`, then `g₀` is good.
* `Singularity.T3GoodElementRamified.hasPropertyM_rootField`: Lemma 3.50.10 for `R = k(ζ)`. If the value of `g₀ ∈ R` is not the value of a `p`-th power, then `R(g₀^{1/p})` has the property M.
* `Singularity.T3GoodElementRamified.isGoodElement_of_mem_adjoin`: an element `g₀ ∈ R` whose value is not the value of a `p`-th power is good.
* `Singularity.T3GoodElementRamified.isGoodElement_of_valuation_sub_pow_ne`: Proposition 7.4.28, part 5. If `v (c - b ^ p)` is not the value of a `p`-th power, then `c` is good.
* `Singularity.T3GoodElementRamified.stepByPthRootProblem_of_hasRationalHenselianSubfield`: Theorem 7.4.27, part 3. If HR holds for each field of the Setting with `d = m + 1`, then (UP_m) holds.

## The proof

Let `F` be a rational complete field with a rational coordinate system `ζ`, and put `R = k(ζ)`. Let `g = c - b ^ p`.

1. The element `c` is good if and only if `g` is good (Proposition 7.4.28, part 3). The value of `g` is not in `pΓ`, so `g` is not a `p`-th power.
2. Lemma 7.4.10, part 4, gives `g₀ ∈ R` with `v g₀ = v g` and an automorphism `φ` of the valued field `F` over `k` with `φ g = g₀`. By Proposition 7.4.28, part 1, it is sufficient to show that `g₀` is good.
3. The field `R` is in the Setting, and `R = k(ζ)` is its own field `k(x, t)`, so HR holds for `R`. Proposition 3.50.7 gives the property M for `R`. If the value group is finitely generated, then the proof of Target T1 gives M directly.
4. The value of `g₀` is not in `pΓ_R`. Lemma 3.50.10 (`Singularity.T7GoodRing.propertyMRamifiedRadicalStep`) gives the property M for `R' = R(g₀^{1/p})`, and Proposition 3.50.7 gives HR for `R'`.
5. The field `R'` is in the Setting with the completion `F(g₀^{1/p})` and `d(R') = m + 1` (Lemma 7.4.10, part 4). Theorem 7.4.9, part 1 (`Singularity.T3StepCompletion.hasRationalHenselianSubfield_iff_of_dense`), gives that `F(g₀^{1/p})` is a rational complete field. So `g₀` is good (`Singularity.T3StepCriterion.isGoodElement_iff`).

Theorem 7.4.27, part 3, has the same proof without steps 3 and 4: the hypothesis gives HR for `R'` directly.

## The scope

* Proposition 7.4.28, part 5, uses the named hypothesis `Singularity.T3Assembly.RationalM` (Theorem 3.47.2, part 3, in case (a), which is Theorem 7.5.30). The handbook proof uses it through Proposition 3.50.7 and Lemma 3.50.10. It is a result of the project with cited input, and it is not in Lean. The status line of Proposition 7.4.28 in the handbook says that part 5 depends on it.
* Theorem 7.4.27, part 3, is stated with the hypothesis that HR holds for each field of the Setting with `d = m + 1`, that is, with `IsAnalyticCompletion p m V`. The handbook asks HR for each field of the Setting. The proof uses it only for fields with `d = m + 1`.
* Theorem 7.4.27, part 1, uses the statement (UP-rat_m), which is not in Lean. Parts 2 and 4 are boxes B7b and B7c of #673, and they are not in this file.
* This file does not prove (UP_m). `Singularity.T3StepByPthRootProof.stepByPthRootProblem_holds` proves it for each `m` (#1035), and `Singularity.T3Main` proves Target T3 (#1065).

## References

* The handbook, Volume 9, Section 7.4: Theorem 7.4.9, part 1, Lemma 7.4.10, part 4, Theorem 7.4.27, part 3, and Proposition 7.4.28, parts 1, 3 and 5.
* The handbook, Volume 9, Section 3.50: Proposition 3.50.7 and Lemma 3.50.10.
* The handbook, Volume 9, Section 6.11: Theorem 6.11.10 and Proposition 6.11.11.
-/

open scoped NNReal

open IntermediateField Polynomial

universe u

namespace Singularity

namespace T3GoodElementRamified

open T1DescentAssembly T2Assembly T3Assembly T3StepCriterion T3RationalComplete T3RationalSetting

/-! ### Proposition 3.50.7 -/

section PropertyM

variable {p r : ℕ} {k K Ω : Type u} [Field k] [IsAlgClosed k] [Field K] [Algebra k K]
  [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω]
  [IsScalarTower k K Ω] {V : ValuationSubring K} [Algebra k V] [IsScalarTower k V K]
  {W : ValuationSubring Ω}

/-- **M gives HR** (Volume 9, Proposition 3.50.7 of the handbook, the step from part 1 to part 3). In the setting of Target T2, let `K` have the property M for `V`. Then HR(`K`) holds. The property M gives a good ring `A` with parameters `x_1, ..., x_r, t` (`Singularity.T7GoodRing.exists_isGoodRing_of_hasPropertyM`), and `K ⊆ k(x, t)^h` (`Singularity.T7GoodRing.le_henselization_of_isGoodRing`). -/
theorem hasRationalHenselianSubfield_of_hasPropertyM (hS : IsT2Setting r k K Ω V W)
    (hM : HasPropertyM k V) : HasRationalHenselianSubfield r k K V W := by
  obtain ⟨A, x, t, hA, -⟩ := T7GoodRing.exists_isGoodRing_of_hasPropertyM hS.data.trdeg
    hS.data.residue_surjective hS.data.rationalRank_eq hM (Z := ∅) (by simp)
  exact ⟨fun i => (x i : K), t, hA.coe_ne_zero, hA.hasFreeValues,
    T7GoodRing.le_henselization_of_isGoodRing hS.comap_eq hS.data.ringKrullDim_eq
      hS.data.residue_surjective hA⟩

/-- **M and HR are equivalent** (Volume 9, Proposition 3.50.7 of the handbook, parts 1 and 3, which is Theorem 7.5.36). Let `p` be a prime and `k` of characteristic `p`. In the setting of Target T2, with the hypothesis `Singularity.T3Assembly.RationalM`, the field `K` has the property M for `V` if and only if HR(`K`) holds. If the value group is finitely generated, then the property M holds by the proof of Target T1. -/
theorem hasPropertyM_iff_hasRationalHenselianSubfield [CharP k p] [Fact p.Prime]
    (hM : RationalM.{u} p r) (hS : IsT2Setting r k K Ω V W) :
    HasPropertyM k V ↔ HasRationalHenselianSubfield r k K V W := by
  refine ⟨hasRationalHenselianSubfield_of_hasPropertyM hS, fun hHR => ?_⟩
  by_cases hfin : Module.Finite ℤ (Additive V.ValueGroupˣ)
  · exact T1PropertyM.propertyMDefectOneFinitelyGenerated_holds p r k K hS.data.isFunctionField
      hS.data.trdeg V hS.data.ringKrullDim_eq hS.data.residue_surjective hfin
      hS.data.rationalRank_eq
  · exact hasPropertyM_of_hasRationalHenselianSubfield hM (Fact.out) hS hfin hHR

end PropertyM

/-! ### A field generated by a subset -/

/-- **A field is generated by its generators.** Let `E = F(s)`. Then the elements of `E` that lie in `s` generate `E` over `F`. -/
theorem adjoin_preimage_eq_top {F E : Type*} [Field F] [Field E] [Algebra F E] (s : Set E) :
    adjoin F (((↑) : adjoin F s → E) ⁻¹' s) = ⊤ := by
  apply IntermediateField.map_injective (adjoin F s).val
  rw [adjoin_map, ← AlgHom.fieldRange_eq_map, fieldRange_val, coe_val,
    Set.image_preimage_eq_of_subset fun x hx => ⟨⟨x, subset_adjoin F s hx⟩, rfl⟩]

/-! ### Theorem 7.4.9, part 1, for `R(g₀^{1/p})` -/

section Root

variable {p m : ℕ} [hp : Fact p.Prime] {k K : Type u} [Field k] [IsAlgClosed k] [CharP k p]
  [Field K] [Algebra k K] [Valued K ℝ≥0] [(Valued.v : Valuation K ℝ≥0).IsNontrivial]
  [CompleteSpace K] [CharP K p]

/-- **HR for `R(g₀^{1/p})` makes `g₀` good** (Volume 9, Theorem 7.4.9, part 1, of the handbook, with Lemma 7.4.10, part 4). Let `K` be a rational complete field of rational rank `m` of the analytic regime, with a rational coordinate system `ζ`, and let `g₀ ∈ R = k(ζ)` not be a `p`-th power. Let `L = K(y)` with `y ^ p = g₀`, with a valuation `w` that extends the valuation of `K`. If HR holds for `R(y)` with the restriction of `w`, then `L` is a rational complete field of rational rank `m`, and so `g₀` is good. -/
theorem isGoodElement_of_hasRationalHenselianSubfield
    (hK : IsRationalCompleteField k (Valued.v : Valuation K ℝ≥0) m) (hdeg : IsAnalyticRegime K p m)
    {ζ : Fin (m + 1) → K} (hζ : IsRationalCoordinateSystem k (Valued.v : Valuation K ℝ≥0) ⊤ ζ)
    {g₀ : K} (hg₀R : g₀ ∈ adjoin k (Set.range ζ)) (hg₀ : g₀ ∉ pthPowers K p)
    {L : Type u} [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L] {y : L}
    (hy : y ^ p = algebraMap K L g₀) (hgen : IntermediateField.adjoin K {y} = ⊤)
    {w : Valuation L ℝ≥0} (hw : ∀ a, w (algebraMap K L a) = Valued.v a)
    (hHR : ∀ W : ValuationSubring (AlgebraicClosure (rootField k ζ y)),
      W.comap (algebraMap (rootField k ζ y) (AlgebraicClosure (rootField k ζ y))) =
        (w.comap (algebraMap (rootField k ζ y) L)).valuationSubring →
      HasRationalHenselianSubfield m k (rootField k ζ y)
        (w.comap (algebraMap (rootField k ζ y) L)).valuationSubring W) :
    IsGoodElement k (Valued.v : Valuation K ℝ≥0) p m g₀ := by
  have hk' : ∀ c : k, c ≠ 0 → w (algebraMap k L c) = 1 := fun c hc => by
    rw [IsScalarTower.algebraMap_apply k K L, hw]
    exact hK.1 c hc
  let := algebraValuationSubring (E := rootField k ζ y) hk'
  have := isScalarTower_valuationSubring (E := rootField k ζ y) hk'
  have hV := Valuation.isEquiv_valuation_valuationSubring (w.comap (algebraMap (rootField k ζ y) L))
  obtain ⟨hD, -, hcomp, hdense, hdeg'⟩ := setting_rootField hK hdeg hζ hg₀R hg₀ hy hgen hw hV
  obtain ⟨W, hW⟩ := T3StepCompletion.exists_comap_eq_algebraicClosure
    (w.comap (algebraMap (rootField k ζ y) L)).valuationSubring
  have hvals : HasRationalValues k w m :=
    hasRationalValues_root hy hgen hw (hasRationalValues_of_isRationalCompleteField hK)
  obtain ⟨-, -, -, -, ζ', hζ', -⟩ := (T3StepCompletion.hasRationalHenselianSubfield_iff_of_dense
    hvals hdense hV hD.isFunctionField hD.trdeg hW hcomp hdeg').mp (hHR W hW)
  exact (isGoodElement_iff hw hy hgen).mpr ⟨fun b hb => hg₀ (hb ▸ pow_mem_pthPowers p b), ζ', hζ'⟩

omit [(Valued.v : Valuation K ℝ≥0).IsNontrivial] [CompleteSpace K] [CharP K p] in
/-- **`R(g₀^{1/p})` has the property M** (Volume 9, Lemma 3.50.10 of the handbook for `ℓ = p`, with Proposition 3.50.7, in the proof of Proposition 7.4.28, part 5). Let `K` be a rational complete field of rational rank `m` of the analytic regime, with a rational coordinate system `ζ`, and let `g₀ ∈ R = k(ζ)` such that `v g₀` is not the value of a `p`-th power. Let `y ^ p = g₀` in a field `L` over `K` with a valuation `w` that extends the valuation of `K`. Then `R(y)` has the property M for the restriction of `w`. The field `R` has HR, since `R = k(ζ)`, and so the property M. -/
theorem hasPropertyM_rootField (hM : RationalM.{u} p m)
    (hK : IsRationalCompleteField k (Valued.v : Valuation K ℝ≥0) m) (hdeg : IsAnalyticRegime K p m)
    {ζ : Fin (m + 1) → K} (hζ : IsRationalCoordinateSystem k (Valued.v : Valuation K ℝ≥0) ⊤ ζ)
    {g₀ : K} (hg₀R : g₀ ∈ adjoin k (Set.range ζ))
    (hval : ∀ a : K, Valued.v g₀ ≠ (Valued.v a : ℝ≥0) ^ p)
    {L : Type u} [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L] {y : L}
    (hy : y ^ p = algebraMap K L g₀) {w : Valuation L ℝ≥0}
    (hw : ∀ a, w (algebraMap K L a) = Valued.v a) :
    HasPropertyM k (w.comap (algebraMap (rootField k ζ y) L)).valuationSubring := by
  set V := ((Valued.v : Valuation K ℝ≥0).comap
    (algebraMap (adjoin k (Set.range ζ)) K)).valuationSubring with hVdef
  -- the valuation subring of `R` and the Setting for `R`
  let : Algebra k V := algebraValuationSubring (E := adjoin k (Set.range ζ)) hK.1
  have : IsScalarTower k V (adjoin k (Set.range ζ)) :=
    isScalarTower_valuationSubring (E := adjoin k (Set.range ζ)) hK.1
  have hV : ((Valued.v : Valuation K ℝ≥0).comap
      (algebraMap (adjoin k (Set.range ζ)) K)).IsEquiv V.valuation :=
    Valuation.isEquiv_valuation_valuationSubring _
  have hD : IsT2Data m k (adjoin k (Set.range ζ)) V := isT2Data_adjoin_range hK hζ hV
  obtain ⟨W₀, hW₀⟩ := T3StepCompletion.exists_comap_eq_algebraicClosure V
  have hS : IsT2Setting m k (adjoin k (Set.range ζ)) (AlgebraicClosure (adjoin k (Set.range ζ)))
      V W₀ := ⟨hD, hW₀⟩
  -- HR for `R`, with `x_i = ζ_{i+1}` and `t = ζ_0`
  let x : Fin m → adjoin k (Set.range ζ) := fun i => ⟨ζ i.succ, subset_adjoin k _ ⟨i.succ, rfl⟩⟩
  let t : adjoin k (Set.range ζ) := ⟨ζ 0, subset_adjoin k _ ⟨0, rfl⟩⟩
  have hx0 : ∀ i, x i ≠ 0 := fun i h =>
    hζ.2.2.1 i ((Valuation.zero_iff _).mpr (congrArg Subtype.val h))
  have hfree : HasFreeValues V x := by
    intro a ha
    have h1 : (Valued.v : Valuation K ℝ≥0).comap (algebraMap (adjoin k (Set.range ζ)) K)
        (laurentMonomial x a) = 1 :=
      (Valuation.isEquiv_iff_val_eq_one.mp hV).mpr ha
    refine hζ.2.2.2.1 a ?_
    rw [← h1, Valuation.comap_apply]
    simp only [laurentMonomial, map_prod, map_zpow₀]
    rfl
  have hset : insert t (Set.range x) = ((↑) : adjoin k (Set.range ζ) → K) ⁻¹' Set.range ζ := by
    ext u
    simp only [Set.mem_insert_iff, Set.mem_range, Set.mem_preimage]
    constructor
    · rintro (rfl | ⟨i, rfl⟩)
      · exact ⟨0, rfl⟩
      · exact ⟨i.succ, rfl⟩
    · rintro ⟨i, hi⟩
      cases i using Fin.cases with
      | zero => exact Or.inl (Subtype.ext hi.symm)
      | succ j => exact Or.inr ⟨j, Subtype.ext hi⟩
  have htopR : adjoin k (insert t (Set.range x)) = ⊤ := by
    rw [hset]
    exact adjoin_preimage_eq_top _
  have hd : DenseSubfield V.valuation (adjoin k (insert t (Set.range x))).toSubfield := by
    rw [htopR]
    intro z b hb
    refine ⟨z, trivial, ?_⟩
    rw [sub_self, map_zero]
    exact zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hb)
  have hHR : HasRationalHenselianSubfield m k (adjoin k (Set.range ζ)) V W₀ :=
    T3RationalDense.hasRationalHenselianSubfield_of_dense hS
      (isAnalyticCompletion_adjoin_range hK hdeg hζ hV) hx0 hfree hd
  have hMR : HasPropertyM k V := (hasPropertyM_iff_hasRationalHenselianSubfield hM hS).mpr hHR
  -- the field `R(y)` over `R`
  have hφ : ∀ r : adjoin k (Set.range ζ),
      (algebraMap K L).comp (algebraMap (adjoin k (Set.range ζ)) K) r ∈ rootField k ζ y :=
    fun r => adjoin.mono k _ _ (Set.subset_insert _ _) (algebraMap_mem_adjoin r.2)
  let : Algebra (adjoin k (Set.range ζ)) (rootField k ζ y) :=
    (((algebraMap K L).comp (algebraMap (adjoin k (Set.range ζ)) K)).codRestrict
      (rootField k ζ y) hφ).toAlgebra
  have : IsScalarTower k (adjoin k (Set.range ζ)) (rootField k ζ y) :=
    IsScalarTower.of_algebraMap_eq fun c => Subtype.ext (IsScalarTower.algebraMap_apply k K L c)
  let z : rootField k ζ y := ⟨y, subset_adjoin k _ (Set.mem_insert y _)⟩
  have hzp : z ^ p = algebraMap (adjoin k (Set.range ζ)) (rootField k ζ y) ⟨g₀, hg₀R⟩ :=
    Subtype.ext hy
  have hint : IsIntegral (adjoin k (Set.range ζ)) z :=
    IsIntegral.of_pow hp.out.pos (by rw [hzp]; exact isIntegral_algebraMap)
  have htop : IntermediateField.adjoin (adjoin k (Set.range ζ)) {z} = ⊤ := by
    refine eq_top_iff.mpr fun u _ => ?_
    have hu : u ∈ adjoin k (((↑) : rootField k ζ y → L) ⁻¹'
        insert y (Set.range (algebraMap K L ∘ ζ))) := by
      rw [show adjoin k (((↑) : rootField k ζ y → L) ⁻¹'
          insert y (Set.range (algebraMap K L ∘ ζ))) = ⊤ from
        adjoin_preimage_eq_top (F := k) (insert y (Set.range (algebraMap K L ∘ ζ)))]
      trivial
    have hle : adjoin k (((↑) : rootField k ζ y → L) ⁻¹'
        insert y (Set.range (algebraMap K L ∘ ζ))) ≤
        (IntermediateField.adjoin (adjoin k (Set.range ζ)) {z}).restrictScalars k := by
      rw [adjoin_le_iff]
      rintro u (hu | ⟨i, hi⟩)
      · have : u = z := Subtype.ext hu
        rw [this]
        exact mem_adjoin_simple_self (adjoin k (Set.range ζ)) z
      · have : u = algebraMap (adjoin k (Set.range ζ)) (rootField k ζ y)
            ⟨ζ i, subset_adjoin k _ ⟨i, rfl⟩⟩ := Subtype.ext hi.symm
        rw [this]
        exact IntermediateField.algebraMap_mem
          (IntermediateField.adjoin (adjoin k (Set.range ζ)) {z}) _
    exact hle hu
  have hadj : Algebra.adjoin (adjoin k (Set.range ζ)) {z} = ⊤ := by
    rw [← adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic, htop, top_toSubalgebra]
  have hcomap : ((w.comap (algebraMap (rootField k ζ y) L)).valuationSubring).comap
      (algebraMap (adjoin k (Set.range ζ)) (rootField k ζ y)) = V := by
    ext r
    rw [hVdef, ValuationSubring.mem_comap, Valuation.mem_valuationSubring_iff,
      Valuation.mem_valuationSubring_iff]
    show w (algebraMap K L (r : K)) ≤ 1 ↔ Valued.v (r : K) ≤ 1
    rw [hw]
  have hvalR : ∀ b : adjoin k (Set.range ζ), V.valuation ⟨g₀, hg₀R⟩ ≠ V.valuation b ^ p := by
    intro b hb
    rw [← map_pow] at hb
    have h := (hV.eq_iff).mpr hb
    simp only [Valuation.comap_apply, map_pow] at h
    exact hval b h
  exact T7GoodRing.propertyMRamifiedRadicalStep p m hM k (adjoin k (Set.range ζ))
    hD.isFunctionField hD.trdeg V hD.ringKrullDim_eq hD.residue_surjective hD.rationalRank_eq hMR
    ⟨g₀, hg₀R⟩ hvalR (rootField k ζ y) z hzp hadj _ hcomap

omit [IsAlgClosed k] [CharP k p] [(Valued.v : Valuation K ℝ≥0).IsNontrivial] [CompleteSpace K] in
/-- **The root field `K[X]/(X ^ p - g₀)`.** Let `g₀ ∉ K^p`. If `g₀` is good when tested in each field `L = K(y)` with `y ^ p = g₀` and a valuation `w` that extends the valuation of `K`, then `g₀` is good. The test field is `K[X]/(X ^ p - g₀)` with the valuation `Singularity.T3StepCriterion.extensionValuation`. -/
theorem isGoodElement_of_forall_root {g₀ : K} (hg₀ : g₀ ∉ pthPowers K p)
    (H : ∀ (L : Type u) [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L] (y : L),
      y ^ p = algebraMap K L g₀ → IntermediateField.adjoin K {y} = ⊤ →
      ∀ w : Valuation L ℝ≥0, (∀ a, w (algebraMap K L a) = Valued.v a) →
        IsGoodElement k (Valued.v : Valuation K ℝ≥0) p m g₀) :
    IsGoodElement k (Valued.v : Valuation K ℝ≥0) p m g₀ := by
  have : Fact (Irreducible (X ^ p - C g₀ : K[X])) :=
    ⟨irreducible_X_pow_sub_C p fun b hb => hg₀ (hb ▸ pow_mem_pthPowers p b)⟩
  exact H _ _ (adjoinRoot_root_pow p g₀) (adjoinRoot_adjoin_eq_top p g₀) _
    (extensionValuation_algebraMap (L := AdjoinRoot (X ^ p - C g₀)) (adjoinRoot_pow_mem p g₀) _)

/-- **An element of `R` with a value outside `pΓ` is good** (Volume 9, Proposition 7.4.28, part 5, of the handbook, the case `g₀ ∈ R`). Let `K` be a rational complete field of rational rank `m` of the analytic regime, with a rational coordinate system `ζ`, and let `g₀ ∈ R = k(ζ)` such that `v g₀` is not the value of a `p`-th power. Then `g₀` is good. The proof uses the hypothesis `Singularity.T3Assembly.RationalM`. -/
theorem isGoodElement_of_mem_adjoin (hM : RationalM.{u} p m)
    (hK : IsRationalCompleteField k (Valued.v : Valuation K ℝ≥0) m) (hdeg : IsAnalyticRegime K p m)
    {ζ : Fin (m + 1) → K} (hζ : IsRationalCoordinateSystem k (Valued.v : Valuation K ℝ≥0) ⊤ ζ)
    {g₀ : K} (hg₀R : g₀ ∈ adjoin k (Set.range ζ))
    (hval : ∀ a : K, Valued.v g₀ ≠ (Valued.v a : ℝ≥0) ^ p) :
    IsGoodElement k (Valued.v : Valuation K ℝ≥0) p m g₀ := by
  have hg₀ : g₀ ∉ pthPowers K p := fun h => by
    obtain ⟨b, hb⟩ := exists_pow_eq_of_mem_pthPowers h
    exact hval b (by rw [← hb, map_pow])
  refine isGoodElement_of_forall_root hg₀ fun L _ _ _ _ y hy hgen w hw => ?_
  refine isGoodElement_of_hasRationalHenselianSubfield hK hdeg hζ hg₀R hg₀ hy hgen hw
    fun W hW => ?_
  have hk' : ∀ c : k, c ≠ 0 → w (algebraMap k L c) = 1 := fun c hc => by
    rw [IsScalarTower.algebraMap_apply k K L, hw]
    exact hK.1 c hc
  let := algebraValuationSubring (E := rootField k ζ y) hk'
  have := isScalarTower_valuationSubring (E := rootField k ζ y) hk'
  obtain ⟨hD, -⟩ := setting_rootField hK hdeg hζ hg₀R hg₀ hy hgen hw
    (Valuation.isEquiv_valuation_valuationSubring _)
  exact hasRationalHenselianSubfield_of_hasPropertyM ⟨hD, hW⟩
    (hasPropertyM_rootField hM hK hdeg hζ hg₀R hval hy hw)

end Root

/-! ### Proposition 7.4.28, part 5, and Theorem 7.4.27, part 3 -/

section Step

variable {p m : ℕ} [hp : Fact p.Prime] {k F : Type u} [Field k] [IsAlgClosed k] [CharP k p]
  [Field F] [Algebra k F]

/-- **A value outside `pΓ` gives a good element** (Volume 9, Proposition 7.4.28, part 5, of the handbook, which is Proposition 6.11.11, part 5). Let `F` be a rational complete field of rational rank `m` of the analytic regime, and let `c, b ∈ F` such that `v (c - b ^ p)` is not the value of a `p`-th power, that is, `ν(c - b^p) ∉ pΓ` in additive notation. Then `c` is good. The proof uses the hypothesis `Singularity.T3Assembly.RationalM`, through Proposition 3.50.7 and Lemma 3.50.10. The condition `c ∉ F^p` of the handbook follows from the hypothesis on the value. -/
theorem isGoodElement_of_valuation_sub_pow_ne (hM : RationalM.{u} p m) {v : Valuation F ℝ≥0}
    (hRC : IsRationalCompleteField k v m) (hdeg : IsAnalyticRegime F p m) {c b : F}
    (hb : ∀ a : F, v (c - b ^ p) ≠ v a ^ p) : IsGoodElement k v p m c := by
  obtain ⟨-, ⟨x₀, hx₀0, hx₀1⟩, hcomp, -, ζ, hζ, -⟩ := id hRC
  have : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
  let : Valued F ℝ≥0 := Valued.mk' v
  have : (Valued.v : Valuation F ℝ≥0).IsNontrivial := ⟨⟨x₀, hx₀0, hx₀1⟩⟩
  have : CompleteSpace F := T3RationalDense.completeSpace_of_isSequentiallyComplete hcomp
  have hpb : IsPBasisFamily p ζ := hζ.isPBasisFamily k hdeg
  have hg : c - b ^ p ∉ pthPowers F p := fun h => by
    obtain ⟨a, ha⟩ := exists_pow_eq_of_mem_pthPowers h
    exact hb a (by rw [← ha, map_pow])
  obtain ⟨j, hj⟩ := hpb.exists_not_mem_adjoin hg
  have hdenseR : DenseSubfield (Valued.v : Valuation F ℝ≥0)
      (IntermediateField.adjoin k (Set.range ζ)).toSubfield := fun z y hy => by
    obtain ⟨c, hc, h⟩ := hζ.2.2.2.2 ⟨z, trivial⟩ ⟨y, trivial⟩
      (fun h0 => hy (congrArg Subtype.val h0))
    exact ⟨(c : F), hc, h⟩
  obtain ⟨g₀, hg₀R, hvg, -, φ, hφ, hφv, -, -⟩ := exists_mem_algEquiv_apply_eq k hpb hj hdenseR
  have hgood : IsGoodElement k v p m g₀ :=
    isGoodElement_of_mem_adjoin hM hRC hdeg hζ hg₀R fun a h => hb a (hvg.symm.trans h)
  rw [← hφ] at hgood
  have key := (isGoodElement_pow_mul_add_pow_iff (k := k) (v := v) (m := m) one_ne_zero
    (c - b ^ p) b).mpr ((isGoodElement_algEquiv_iff φ hφv _).mp hgood)
  rwa [one_pow, one_mul, sub_add_cancel] at key

omit hp in
/-- **HR for the fields of the Setting gives (UP_m)** (Volume 9, Theorem 7.4.27, part 3, of the handbook, which is Theorem 6.11.10, part 3). Let `p` be a prime, and assume that HR(`K`) holds for each field `K` of the Setting of rational rank `m` with `d(K) = m + 1` (`IsAnalyticCompletion p m V`). Then (UP_m) holds, in the form `Singularity.StepByPthRootProblem p m`. The handbook proves part 3 through (UP-rat_m) and part 1. The proof here takes the same steps: Lemma 7.4.10, part 4, moves `s` to `g₀ ∈ R = k(ζ)`, the hypothesis gives HR for `R(g₀^{1/p})`, and Theorem 7.4.9, part 1, gives that `g₀` is good. -/
theorem stepByPthRootProblem_of_hasRationalHenselianSubfield
    (H : ∀ (k K Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K]
      [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω]
      [IsScalarTower k K Ω] (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K]
      (W : ValuationSubring Ω), IsT2Setting m k K Ω V W → IsAnalyticCompletion p m V →
        HasRationalHenselianSubfield m k K V W) :
    StepByPthRootProblem.{u} p m := by
  intro hp' k F _ _ _ _ _ v hRC hdeg s hs
  have : Fact p.Prime := ⟨hp'⟩
  obtain ⟨hk, ⟨x₀, hx₀0, hx₀1⟩, hcomp, -, ζ, hζ, -⟩ := id hRC
  have : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
  let : Valued F ℝ≥0 := Valued.mk' v
  have : (Valued.v : Valuation F ℝ≥0).IsNontrivial := ⟨⟨x₀, hx₀0, hx₀1⟩⟩
  have : CompleteSpace F := T3RationalDense.completeSpace_of_isSequentiallyComplete hcomp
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
  obtain ⟨g₀, hg₀R, -, hg₀, φ, hφ, hφv, -, -⟩ := exists_mem_algEquiv_apply_eq k hpb hj hdenseR
  have hgood : IsGoodElement k v p m g₀ := by
    refine isGoodElement_of_forall_root hg₀ fun L _ _ _ _ y hy hgen w hw => ?_
    refine isGoodElement_of_hasRationalHenselianSubfield hRC hdeg hζ hg₀R hg₀ hy hgen hw
      fun W hW => ?_
    have hk' : ∀ c : k, c ≠ 0 → w (algebraMap k L c) = 1 := fun c hc => by
      rw [IsScalarTower.algebraMap_apply k F L, hw]
      exact hk c hc
    let := algebraValuationSubring (E := rootField k ζ y) hk'
    have := isScalarTower_valuationSubring (E := rootField k ζ y) hk'
    obtain ⟨hD, hL, -⟩ := setting_rootField hRC hdeg hζ hg₀R hg₀ hy hgen hw
      (Valuation.isEquiv_valuation_valuationSubring _)
    exact H k _ _ _ W ⟨hD, hW⟩ hL
  rw [← hφ] at hgood
  exact (isGoodElement_algEquiv_iff φ hφv s).mp hgood

end Step

end T3GoodElementRamified

end Singularity
