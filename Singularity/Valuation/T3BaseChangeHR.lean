/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3FiniteExtensionHR
import Singularity.Valuation.T3DistanceBound
import Singularity.Valuation.T3PerturbStep

/-!
# HR after a purely inseparable extension of the base

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box B8 of the proof tree. It proves Theorem 7.4.19 of Volume 9 of the handbook (Theorem 6.9.9 in Chapter 6) in the case `d = m + 1`, from the data of Proposition 7.4.15 (Proposition 6.9.5). Let `F` be finitely generated over `k` with `[F̂ : F̂^p] = p ^ (m + 1)`, let `x ∈ F^m` have values that are linearly independent over `ℚ`, and let `F` be separable over `k(x, t)`. Let `u_i ^ p ^ n = x_i`, and put `F_n = F(u)` and `E_n = F^{p^n}(x)`. Let `l` be finite and separable over `K̂_n` and let `T` be at the distance `ρ < ∞` from the algebraic closure of `l`, with `F̂_n` the closure of `l(T)`. Let `B` be a field with `F ⊆ B ⊆ F_n` such that `T` lies in the closure of `B`. Then there are `y ∈ F_n^m` and `T' ∈ B` such that HR(`F_n`) holds with `(y, T')` and HR(`E_n`) holds with `(y ^ p ^ n, T' ^ p ^ n)`.

## Main results

* `Singularity.T3BaseChangeHR.hrWith_fieldFn_of_coordinate`: Theorem 7.4.19 (Theorem 6.9.9), the case `d = m + 1`, from the data of Proposition 7.4.15, with `T'` in a given field `B`. This is also the remark after Theorem 7.4.19, which Proposition 7.4.25 (Proposition 6.9.14) uses with `B = F`.
* `Singularity.T3BaseChangeHR.hrWith_of_le_henselization`: the perturbation step of the proof of Theorem 7.4.19. If `L ⊆ h_Ω(k(y, T'))` with `y ∈ h_Ω(L)^m`, then some `y' ∈ L^m` gives HR(`L`) with `(y', T')` and HR(`φ_n(L)`) with `(φ_n(y'), φ_n(T'))`.
* `Singularity.T3BaseChangeHR.map_fieldFn`: the Frobenius map `φ_n` carries `F_n` onto `E_n` (Lemma 7.4.12, which is Lemma 6.9.1).
* `Singularity.T3BaseChangeHR.pDegree_closure_fieldFn`: `d(F_n) = d(F)` (Lemma 7.4.12, part 1).
* `Singularity.T3BaseChangeHR.isSeparable_fieldFn` and `algebraicIndependent_pairFamily_root`: `F_n` is separable over `k(u, t)` (Lemma 7.4.12, part 5).
* `Singularity.T3BaseChangeHR.algebraicIndependent_of_isAlgebraic`: the count of transcendence degrees that shows that `ζ = (T', y)` is algebraically independent over `k`.
* `Singularity.T3BaseChangeHR.isLimit_iff_mem_closure`, `isClosedField_iff` and `isSeqComplete`: the limits of `T3QuotedInputs` are the limits of the topology of `Ω`.

## The proof

The data of Proposition 7.4.15 and Proposition 7.4.18 (`T3FiniteExtensionHR.exists_finite_extension_hr`) give `T' ∈ B`, a field `F'` with `F_n ⊆ F' ⊆ H = h_Ω(F_n)` and `y ∈ F'^m` with free values and `h_Ω(k(y, T')) = H`. The field `H` is algebraic over `k(ζ)` for `ζ = (T', y)`, and `(t, u)` is algebraically independent over `k`, so `ζ` is algebraically independent over `k` (`algebraicIndependent_of_isAlgebraic`). The field `F_n` has `d(F_n) = m + 1` (`pDegree_closure_fieldFn`). Theorem 7.2.15 (Theorem 6.8.12), through `T3DistanceBound`, shows that `ζ` is analytically bounded. The field `F_n` is dense in `H` (`henselization_le_closureField`), so there are `y'_i ∈ F_n` close to `y_i`. The perturbation of generators (Theorem 3.52.6) gives `h_Ω(k(y', T')) = H`, and so HR(`F_n`) with `(y', T')` (`T3PerturbStep.hrWith_map_of_perturbation`). Lemma 7.4.12, part 4 (`T3FrobeniusLink.hrWith_frobenius_iff`), gives HR(`E_n`) with `(φ_n(y'), φ_n(T'))`.

## The scope

* The theorem of Knaf and Kuhlmann enters as the named hypothesis `T3QuotedInputs.KnafKuhlmannTrivialBase`, through Proposition 7.4.18. It is quoted from [KK05, Theorem 3.4]. The perturbation of generators, Theorem 3.52.6, enters as the named hypothesis `T3QuotedInputs.PerturbationOfGenerators`.
* The data `l`, `T` and `ρ` of Proposition 7.4.15 are hypotheses of `hrWith_fieldFn_of_coordinate`. The step from the theorem of Temkin (`T3SplitDisc.exists_splitDisc`) to these data, with `n₀`, is not in this file.
* The case `d ≤ m` of Theorem 7.4.19 is not in this file. It uses Theorem 7.3.12 (`T3CaseDAtMostM.caseDAtMostM`), which is stated for an abstract valued field `F`, and not for a subfield of `Ω`.
* The fields `F_n` and `E_n` are `fieldFn k F u` and `fieldEn p F x n`, with `u_i ^ p ^ n = x_i`. The statement "HR(`L`) holds with `(y, t)`" is `T3FrobeniusLink.HRWith`.
* The valuation is `ν = Valued.v` with values in `ℝ≥0`, in the multiplicative notation. The condition "trivial on `k` with the residue field `k`" and the free values are stated for the valuation ring of `ν`.
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it, and it does not prove a part of a proof of it.

## References

* The handbook, Volume 9, Section 7.4: Theorem 7.4.19, Proposition 7.4.18, Proposition 7.4.15 and Lemma 7.4.12. Section 7.2: Theorem 7.2.15.
* The handbook, Volume 9, Section 6.9: Theorem 6.9.9, Proposition 6.9.8, Proposition 6.9.5 and Lemma 6.9.1. Section 6.8: Theorem 6.8.12.
* The handbook, Volume 9, Section 3.52: Lemma 3.52.1 and Theorem 3.52.6.
* [KK05] H. Knaf and F.-V. Kuhlmann, Abhyankar places admit local uniformization in any characteristic, Theorem 3.4.
-/

open IntermediateField
open scoped NNReal

namespace Singularity

namespace T3BaseChangeHR

open T1DescentAssembly T3QuotedInputs T3SeparableTower T3FrobeniusLink T3ClosurePDegree
  T3CompletionDegree T3AxSenTate T3FiniteExtensionHR

universe u

section Limits

variable {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0] [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial]

/-- **Limits are the points of the closure** (Volume 9, Section 7.4 and Section 6.9 of the handbook, the limits of Proposition 7.4.15, which is Proposition 6.9.5). For the valuation ring `W` of the valuation of `Ω`, the element `y` is a limit of elements of `A` if and only if `y` lies in the closure of `A`. -/
theorem isLimit_iff_mem_closure {A : Set Ω} {y : Ω} :
    IsLimit (Valued.v : Valuation Ω ℝ≥0).valuationSubring A y ↔ y ∈ closure A := by
  have he := Valuation.isEquiv_valuation_valuationSubring (Valued.v : Valuation Ω ℝ≥0)
  rw [T3PDegreeAtMostM.mem_closure_iff_valuation]
  constructor
  · intro h ε hε
    obtain ⟨z, hz0, hz⟩ := T3DistanceBound.exists_ne_zero_valuation_le (Ω := Ω) hε
    obtain ⟨a, haA, ha⟩ := h z hz0
    exact ⟨a, haA, lt_of_lt_of_le (he.lt_iff_lt.2 ha) hz⟩
  · intro h z hz0
    obtain ⟨a, haA, ha⟩ := h _ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hz0))
    exact ⟨a, haA, he.lt_iff_lt.1 ha⟩

/-- **Closed fields** (Volume 9, Section 7.4 and Section 6.9 of the handbook, the closed fields of Proposition 7.4.15, which is Proposition 6.9.5). A subfield of `Ω` is closed for the limits of `W` if and only if it is closed. -/
theorem isClosedField_iff {A : Subfield Ω} :
    IsClosedField (Valued.v : Valuation Ω ℝ≥0).valuationSubring A ↔ IsClosed (A : Set Ω) := by
  rw [← closure_subset_iff_isClosed]
  exact ⟨fun h y hy => h y (isLimit_iff_mem_closure.2 hy),
    fun h y hy => h (isLimit_iff_mem_closure.1 hy)⟩

/-- **A complete field is sequentially complete** for the valuation ring of its valuation (Volume 9, Section 7.4 and Section 6.9 of the handbook, the Setting of Proposition 7.4.15, which is Proposition 6.9.5). -/
theorem isSeqComplete [CompleteSpace Ω] :
    IsSeqComplete (Valued.v : Valuation Ω ℝ≥0).valuationSubring := by
  have he := Valuation.isEquiv_valuation_valuationSubring (Valued.v : Valuation Ω ℝ≥0)
  intro s hs
  let := rankOne (Valued.v : Valuation Ω ℝ≥0)
  let := Valued.toNormedField Ω ℝ≥0
  have hc : CauchySeq s := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨z, hz0, hz⟩ :=
      T3DistanceBound.exists_ne_zero_valuation_le (Ω := Ω) (ε := ⟨ε, hε.le⟩) hε
    obtain ⟨N, hN⟩ := hs z hz0
    refine ⟨N, fun i hi j hj => ?_⟩
    rw [dist_eq_norm, norm_eq]
    exact lt_of_lt_of_le (NNReal.coe_lt_coe.2 (he.lt_iff_lt.2 (hN i hi j hj))) hz
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨y, fun z hz0 => ?_⟩
  have hz : (0 : ℝ) < ((Valued.v z : ℝ≥0) : ℝ) :=
    NNReal.coe_pos.2 (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hz0))
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hy) _ hz
  refine ⟨N, fun i hi => he.lt_iff_lt.1 ?_⟩
  have := hN i hi
  rw [dist_eq_norm, norm_eq] at this
  exact_mod_cast this

end Limits

section Indep

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]

/-- **Algebraic independence by counting** (Volume 9, the transcendence degree argument in the proofs of Theorem 7.4.19 and Proposition 7.4.18 of the handbook, which are Theorem 6.9.9 and Proposition 6.9.8). Let `κ` be a family of `N` elements of `Ω` that is algebraically independent over `k`, and let each `κ_j` be algebraic over `k(ζ)`, where `ζ` has at most `N` elements. Then `ζ` is algebraically independent over `k`. -/
theorem algebraicIndependent_of_isAlgebraic {a b : ℕ} {ζ : Fin a → Ω} {κ : Fin b → Ω}
    (hκ : AlgebraicIndependent k κ) (hcard : a ≤ b)
    (halg : ∀ j, IsAlgebraic (adjoin k (Set.range ζ)) (κ j)) :
    AlgebraicIndependent k ζ := by
  set E := adjoin k (Set.range ζ)
  set A := (algebraicClosure E Ω).restrictScalars k
  have hζA : ∀ i, ζ i ∈ A := fun i =>
    mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨ζ i, subset_adjoin k _ ⟨i, rfl⟩⟩ : E))
  have hκA : ∀ j, κ j ∈ A := fun j => mem_algebraicClosure_iff.2 (halg j)
  let ζ' : Fin a → A := fun i => ⟨ζ i, hζA i⟩
  let κ' : Fin b → A := fun j => ⟨κ j, hκA j⟩
  have hκ' : AlgebraicIndependent k κ' := AlgebraicIndependent.of_comp A.val hκ
  have hle := hκ'.lift_cardinalMk_le_trdeg
  have halg' : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range ζ')) A := by
    set R := Algebra.adjoin k (Set.range ζ')
    have hmap : R.map A.val = Algebra.adjoin k (Set.range ζ) := by
      rw [AlgHom.map_adjoin, ← Set.range_comp]
      rfl
    let e : R ≃ₐ[k] Algebra.adjoin k (Set.range ζ) :=
      (Subalgebra.equivMapOfInjective R A.val Subtype.val_injective).trans
        (Subalgebra.equivOfEq _ _ hmap)
    refine ⟨fun a => ?_⟩
    have hz : IsAlgebraic (Algebra.adjoin k (Set.range ζ)) (a : Ω) :=
      isAlgebraic_adjoin_iff.1 (mem_algebraicClosure_iff.1 a.2)
    exact hz.of_ringHom_of_comp_eq e.toRingEquiv.toRingHom A.val.toRingHom
      e.surjective Subtype.val_injective (RingHom.ext fun _ => rfl)
  have hb := Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite k ζ'
    (le_trans (by simpa using hcard) hle)
  exact hb.1.map' (f := A.val) Subtype.val_injective

end Indep

section Transfer

variable {Ω K₁ K₂ : Type*} [Field Ω] [Field K₁] [Field K₂] [Algebra K₁ Ω] [Algebra K₂ Ω]

/-- **The inclusion of two fields of `Ω`** (Volume 9, Theorem 7.4.19 of the handbook, which is Theorem 6.9.9, a transfer step). If the image of `K₁` in `Ω` lies in the image of `K₂`, this is the map `K₁ → K₂` over `Ω`. -/
noncomputable def rangeHom (h : Set.range (algebraMap K₁ Ω) ⊆ Set.range (algebraMap K₂ Ω)) :
    K₁ →+* K₂ :=
  (RingHom.rangeRestrictFieldEquiv (algebraMap K₂ Ω)).symm.toRingHom.comp
    ((algebraMap K₁ Ω).codRestrict _ fun c => (RingHom.mem_fieldRange).2 (h ⟨c, rfl⟩))

theorem algebraMap_rangeHom (h : Set.range (algebraMap K₁ Ω) ⊆ Set.range (algebraMap K₂ Ω))
    (c : K₁) : algebraMap K₂ Ω (rangeHom h c) = algebraMap K₁ Ω c := by
  set e := RingHom.rangeRestrictFieldEquiv (algebraMap K₂ Ω)
  have he : ∀ w, algebraMap K₂ Ω (e.symm w) = (w : Ω) := fun w => by
    conv_rhs => rw [← e.apply_symm_apply w]
    rfl
  exact he _

/-- **Separability over a larger field** (Volume 9, Theorem 7.4.19 of the handbook, which is Theorem 6.9.9, a transfer step). If the image of `K₁` lies in the image of `K₂` and `z` is separable over `K₁`, then `z` is separable over `K₂`. -/
theorem isSeparable_of_range_subset
    (h : Set.range (algebraMap K₁ Ω) ⊆ Set.range (algebraMap K₂ Ω)) {z : Ω}
    (hz : IsSeparable K₁ z) : IsSeparable K₂ z := by
  let := (rangeHom h).toAlgebra
  have : IsScalarTower K₁ K₂ Ω := IsScalarTower.of_algebraMap_eq fun c =>
    (algebraMap_rangeHom h c).symm
  exact hz.tower_top K₂

/-- **Algebraic over a larger field** (Volume 9, Theorem 7.4.19 of the handbook, which is Theorem 6.9.9, a transfer step). If the image of `K₁` lies in the image of `K₂` and `z` is algebraic over `K₁`, then `z` is algebraic over `K₂`. -/
theorem isAlgebraic_of_range_subset
    (h : Set.range (algebraMap K₁ Ω) ⊆ Set.range (algebraMap K₂ Ω)) {z : Ω}
    (hz : IsAlgebraic K₁ z) : IsAlgebraic K₂ z := by
  let := (rangeHom h).toAlgebra
  have : IsScalarTower K₁ K₂ Ω := IsScalarTower.of_algebraMap_eq fun c =>
    (algebraMap_rangeHom h c).symm
  exact hz.tower_top K₂

end Transfer

section Core

variable {Ω : Type u} [Field Ω] [Valued Ω ℝ≥0] [IsAlgClosed Ω] [CompleteSpace Ω]
  [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial] {p : ℕ} [hp : Fact p.Prime] [CharP Ω p]
  {k : Subfield Ω} [IsAlgClosed k] {m : ℕ}

/-- **The closure of an intermediate field** (Volume 9, Theorem 7.4.19 of the handbook, which is Theorem 6.9.9). The closure `L̂` of `L` in `Ω`, as an intermediate field of `Ω | k`. -/
noncomputable def closureField (L : IntermediateField k Ω) : IntermediateField k Ω :=
  L.toSubfield.topologicalClosure.toIntermediateField fun c =>
    Subfield.le_topologicalClosure _ (L.algebraMap_mem c)

omit [IsAlgClosed Ω] [CompleteSpace Ω] [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial]
  [IsAlgClosed k] in
theorem coe_closureField (L : IntermediateField k Ω) :
    (closureField L : Set Ω) = closure (L : Set Ω) :=
  T3ClosurePDegree.coe_topologicalClosure _

omit [IsAlgClosed k] [CharP Ω p] in
/-- **The henselization lies in the closure** (Volume 9, Lemma 3.52.1, part 1, with fact (F2), of the handbook, as in the proof of Theorem 7.4.19, which is Theorem 6.9.9). The field `F_n` is dense in `H`. -/
theorem henselization_le_closureField {L : IntermediateField k Ω}
    (hLv : ∃ a ∈ L, Valued.v a ≠ 0 ∧ Valued.v a ≠ 1) :
    henselization (Valued.v : Valuation Ω ℝ≥0) L ≤ closureField L := by
  refine T3HenselComplete.henselization_le_of_isClosed
    (fun a ha => Subfield.le_topologicalClosure L.toSubfield ha) ?_ hLv
  rw [coe_closureField]
  exact _root_.isClosed_closure

omit [Valued Ω ℝ≥0] [IsAlgClosed Ω] [CompleteSpace Ω] [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial]
  [CharP Ω p] in
/-- **A perfect field** (Volume 9, Lemma 7.4.12 of the handbook, which is Lemma 6.9.1). Each element of the algebraically closed field `k` is a `p`-th power. -/
theorem exists_pow_eq (a : Ω) (ha : a ∈ k) : ∃ b ∈ k, b ^ p = a := by
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (⟨a, ha⟩ : k) hp.out.pos
  exact ⟨b, b.2, congrArg Subtype.val hb⟩

omit [IsAlgClosed Ω] [CompleteSpace Ω] [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial] in
/-- **Free values are not `1`** (Volume 9, Proposition 7.4.18, Step 3, of the handbook, which is Proposition 6.9.8). If `m > 0` and the values of `y` are linearly independent over `ℚ`, then the value of `y_0` is not `1`. -/
theorem valuation_ne_one_of_hasFreeValues (hm : 0 < m) {y : Fin m → Ω}
    (hy : HasFreeValues (Valued.v : Valuation Ω ℝ≥0).valuationSubring y) :
    (Valued.v : Valuation Ω ℝ≥0).valuationSubring.valuation (y ⟨0, hm⟩) ≠ 1 := fun h => by
  have h0 := hy (Pi.single ⟨0, hm⟩ 1) (by rw [laurentMonomial_single]; simpa using h)
  simpa using congrFun h0 ⟨0, hm⟩

omit [Valued Ω ℝ≥0] [CompleteSpace Ω] [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial] [CharP Ω p]
  [IsAlgClosed k] [IsAlgClosed Ω] in
/-- **The field `k(ζ)` as a subfield** (Volume 9, Theorem 7.4.19 of the handbook, which is Theorem 6.9.9, a transfer step). -/
theorem adjoin_toSubfield_eq_genField (ζ : Fin m → Ω) :
    (adjoin k (Set.range ζ)).toSubfield = genField k ζ := by
  rw [adjoin_toSubfield]
  congr 1
  ext a
  constructor
  · rintro (⟨c, rfl⟩ | h)
    · exact Or.inl c.2
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl ⟨⟨a, h⟩, rfl⟩
    · exact Or.inr h

include hp in
/-- **The perturbation step for HR(`L`) and HR(`φ_n(L)`)** (Volume 9, Theorem 7.4.19 of the handbook, which is Theorem 6.9.9, the case `d = m + 1` after Proposition 7.4.18). Assume the perturbation of generators (Theorem 3.52.6). Let `L` be a field with `d(L) = m + 1` and a valuation that is not trivial, let `T' ∈ L`, and let `y ∈ h_Ω(L)^m` be nonzero with free values, such that `ζ = (T', y)` is algebraically independent over `k` and `L ⊆ h_Ω(k(y, T'))`. Then there is `y' ∈ L^m` such that HR(`L`) holds with `(y', T')` and HR(`φ_n(L)`) holds with `(φ_n(y'), φ_n(T'))`. The analytic bound comes from Theorem 7.2.15 (`T3DistanceBound.exists_isAnalyticBound_valuationSubring`). -/
theorem hrWith_of_le_henselization (hP : PerturbationOfGenerators.{u})
    (hW : ringKrullDim (Valued.v : Valuation Ω ℝ≥0).valuationSubring = 1) (hm : 0 < m)
    {L : IntermediateField k Ω} (hLv : ∃ a ∈ L, Valued.v a ≠ 0 ∧ Valued.v a ≠ 1)
    (hd : pDegree L.toSubfield.topologicalClosure p = p ^ (m + 1)) {T' : Ω} (hT' : T' ∈ L)
    {y : Fin m → Ω} (hyL : ∀ i, y i ∈ henselization (Valued.v : Valuation Ω ℝ≥0) L)
    (hy0 : ∀ i, y i ≠ 0) (hy : HasFreeValues (Valued.v : Valuation Ω ℝ≥0).valuationSubring y)
    (hind : AlgebraicIndependent k (Fin.cons T' y : Fin (m + 1) → Ω))
    (hLH : L ≤ henselization (Valued.v : Valuation Ω ℝ≥0) (adjoin k (insert T' (Set.range y))))
    (n : ℕ) :
    ∃ y' : Fin m → Ω, (∀ i, y' i ∈ L) ∧
      HRWith k (Valued.v : Valuation Ω ℝ≥0).valuationSubring L.toSubfield y' T' ∧
      HRWith k (Valued.v : Valuation Ω ℝ≥0).valuationSubring
        (L.toSubfield.map (iterateFrobenius Ω p n)) (fun i => y' i ^ p ^ n) (T' ^ p ^ n) := by
  set v := (Valued.v : Valuation Ω ℝ≥0)
  set W := v.valuationSubring
  set ζ : Fin (m + 1) → Ω := Fin.cons T' y with hζ
  have hrange : Set.range ζ = insert T' (Set.range y) := Fin.range_cons T' y
  have hyc : ∀ i, y i ∈ L.toSubfield.topologicalClosure := fun i =>
    henselization_le_closureField hLv (hyL i)
  have hLH' : ∀ a ∈ L.toSubfield, a ∈ henselization W.valuation (adjoin k (Set.range ζ)) := by
    intro a ha
    rw [hrange, henselization_valuationSubring]
    exact hLH ha
  have hLalg : L.toSubfield ≤ algClosure (genField k ζ) := by
    intro a ha
    have h1 : IsAlgebraic (adjoin k (Set.range ζ)) a :=
      (isSeparable_of_mem_henselization (hLH' a ha)).isIntegral.isAlgebraic
    refine mem_algebraicClosure_iff.2 (isAlgebraic_of_range_subset ?_ h1)
    rintro _ ⟨c, rfl⟩
    refine ⟨⟨c, ?_⟩, rfl⟩
    rw [← adjoin_toSubfield_eq_genField]
    exact c.2
  have hζc : ∀ j, ζ j ∈ L.toSubfield.topologicalClosure := fun j => by
    refine Fin.cases ?_ (fun i => ?_) j
    · exact Subfield.le_topologicalClosure _ hT'
    · simpa [hζ] using hyc i
  obtain ⟨c, hc0, hc⟩ := T3DistanceBound.exists_isAnalyticBound_valuationSubring
    (fun a ha => exists_pow_eq (p := p) a ha) ζ hind
    (fun a ha => L.algebraMap_mem (⟨a, ha⟩ : k)) hζc hLalg hLv hd
  have hnt : ∃ a ∈ adjoin k (Set.range ζ), a ≠ 0 ∧ W.valuation a ≠ 1 :=
    ⟨y ⟨0, hm⟩, subset_adjoin k _ ⟨Fin.succ ⟨0, hm⟩, rfl⟩, hy0 _,
      valuation_ne_one_of_hasFreeValues hm hy⟩
  have hdense : ∀ i, IsLimit W L.toSubfield (y i) := fun i =>
    isLimit_iff_mem_closure.2 (hyc i)
  obtain ⟨y', hy'L, -, h⟩ := T3PerturbStep.hrWith_map_of_perturbation hP W hW hT' hy0 hy hind hnt
    hc0 hc hLH' hdense n
  exact ⟨y', hy'L, (hrWith_frobenius_iff n).2 h, h⟩

end Core

section Tower

variable {Ω : Type*} [Field Ω] {p : ℕ} [hp : Fact p.Prime] [CharP Ω p] {k : Subfield Ω} {m : ℕ}

variable (k) in
/-- **The field `F_n = F(u)`** (Volume 9, Section 7.4 of the handbook, before Lemma 7.4.12, which is Lemma 6.9.1). For `u_i ^ p ^ n = x_i` this is the field `F(x^{1/p^n})`. -/
def fieldFn (F : IntermediateField k Ω) (u : Fin m → Ω) : IntermediateField k Ω :=
  adjoin k ((F : Set Ω) ∪ Set.range u)

variable (p) in
/-- **The field `E_n = K.F^{p^n}`** (Volume 9, Section 7.4 of the handbook, before Lemma 7.4.12, which is Lemma 6.9.1). It is the field `F^{p^n}(x)`, generated by the `p^n`-th powers of the elements of `F` and by `x`. -/
def fieldEn (F : IntermediateField k Ω) (x : Fin m → Ω) (n : ℕ) : Subfield Ω :=
  Subfield.closure ((F.toSubfield.map (iterateFrobenius Ω p n) : Set Ω) ∪ Set.range x)

theorem subset_fieldFn (F : IntermediateField k Ω) (u : Fin m → Ω) :
    (F : Set Ω) ⊆ fieldFn k F u := fun _ ha => subset_adjoin k _ (Or.inl ha)

theorem mem_fieldFn (F : IntermediateField k Ω) (u : Fin m → Ω) (i : Fin m) :
    u i ∈ fieldFn k F u := subset_adjoin k _ (Or.inr ⟨i, rfl⟩)

/-- **The Frobenius map carries `F_n` onto `E_n`** (Volume 9, Lemma 7.4.12 of the handbook, which is Lemma 6.9.1). -/
theorem map_fieldFn (F : IntermediateField k Ω) (n : ℕ) {x u : Fin m → Ω}
    (hu : ∀ i, u i ^ p ^ n = x i) :
    (fieldFn k F u).toSubfield.map (iterateFrobenius Ω p n) = fieldEn p F x n := by
  apply le_antisymm
  · rw [Subfield.map_le_iff_le_comap, fieldFn, adjoin_toSubfield, Subfield.closure_le]
    rintro _ (⟨c, rfl⟩ | ha | ⟨i, rfl⟩)
    · exact Subfield.subset_closure (Or.inl (Subfield.mem_map.2 ⟨_, F.algebraMap_mem c, rfl⟩))
    · exact Subfield.subset_closure (Or.inl (Subfield.mem_map.2 ⟨_, ha, rfl⟩))
    · rw [SetLike.mem_coe, Subfield.mem_comap, iterateFrobenius_def, hu]
      exact Subfield.subset_closure (Or.inr ⟨i, rfl⟩)
  · rw [fieldEn, Subfield.closure_le]
    rintro _ (⟨a, ha, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨a, subset_fieldFn F u ha, rfl⟩
    · refine ⟨u i, mem_fieldFn F u i, ?_⟩
      rw [iterateFrobenius_def, hu]

/-- **The field `F_n` is finitely generated** (Volume 9, Lemma 7.4.12, part 1, of the handbook, which is Lemma 6.9.1, part 1). -/
theorem fg_fieldFn {F : IntermediateField k Ω} (hF : F.FG) (u : Fin m → Ω) :
    (fieldFn k F u).FG := by
  classical
  obtain ⟨S, hS⟩ := hF
  refine ⟨S ∪ Finset.univ.image u, le_antisymm ?_ ?_⟩
  · rw [adjoin_le_iff]
    intro a ha
    simp only [Finset.coe_union, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_union, SetLike.mem_coe] at ha
    rcases ha with ha | ⟨i, rfl⟩
    · exact subset_fieldFn F u (hS ▸ subset_adjoin k _ ha)
    · exact mem_fieldFn F u i
  · rw [fieldFn, adjoin_le_iff]
    rintro a (ha | ⟨i, rfl⟩)
    · rw [← hS] at ha
      exact adjoin.mono k _ _ (by simp) ha
    · exact subset_adjoin k _ (by simp)

omit [Field Ω] [hp : Fact p.Prime] [CharP Ω p] in
theorem pairFamily_comp_finSuccEquiv (x : Fin m → Ω) (t : Ω) :
    pairFamily x t ∘ finSuccEquiv m = Fin.cons t x := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j <;> simp [pairFamily]

omit [hp : Fact p.Prime] [CharP Ω p] in
theorem algebraicIndependent_pairFamily_iff {x : Fin m → Ω} {t : Ω} :
    AlgebraicIndependent k (pairFamily x t) ↔
      AlgebraicIndependent k (Fin.cons t x : Fin (m + 1) → Ω) := by
  rw [← pairFamily_comp_finSuccEquiv, algebraicIndependent_equiv]

omit [hp : Fact p.Prime] [CharP Ω p] in
/-- **The family `(u, t)` is algebraically independent** (Volume 9, Lemma 7.4.12, part 5, of the handbook, which is Lemma 6.9.1, part 5). If `(x, t)` is algebraically independent over `k` and `u_i ^ p ^ n = x_i`, then `(u, t)` is algebraically independent over `k`. -/
theorem algebraicIndependent_pairFamily_root {x u : Fin m → Ω} {t : Ω} (n : ℕ)
    (hind : AlgebraicIndependent k (pairFamily x t)) (hu : ∀ i, u i ^ p ^ n = x i) :
    AlgebraicIndependent k (pairFamily u t) := by
  rw [algebraicIndependent_pairFamily_iff] at hind ⊢
  have hmem : ∀ j, (Fin.cons t x : Fin (m + 1) → Ω) j ∈
      adjoin k (Set.range (Fin.cons t u : Fin (m + 1) → Ω)) := fun j => by
    refine Fin.cases ?_ (fun i => ?_) j
    · exact subset_adjoin k _ ⟨0, rfl⟩
    · have hi : u i ∈ adjoin k (Set.range (Fin.cons t u : Fin (m + 1) → Ω)) :=
        subset_adjoin k _ ⟨i.succ, rfl⟩
      show x i ∈ _
      rw [← hu i]
      exact pow_mem hi _
  exact algebraicIndependent_of_isAlgebraic hind le_rfl fun j =>
    isAlgebraic_algebraMap (⟨_, hmem j⟩ : adjoin k (Set.range (Fin.cons t u : Fin (m + 1) → Ω)))

omit [hp : Fact p.Prime] [CharP Ω p] in
/-- **The field `F_n` is separable over `k(u, t)`** (Volume 9, Lemma 7.4.12, part 5, of the handbook, which is Lemma 6.9.1, part 5, the claim on `F_n`). -/
theorem isSeparable_fieldFn {F : IntermediateField k Ω} {x u : Fin m → Ω} {t : Ω} (n : ℕ)
    (hsep : ∀ z ∈ F, IsSeparable (adjoin k (insert t (Set.range x))) z)
    (hu : ∀ i, u i ^ p ^ n = x i) (z : Ω) (hz : z ∈ fieldFn k F u) :
    IsSeparable (adjoin k (insert t (Set.range u))) z := by
  set M := adjoin k (insert t (Set.range u))
  have hxM : adjoin k (insert t (Set.range x)) ≤ M := by
    rw [adjoin_le_iff]
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact subset_adjoin k _ (Set.mem_insert _ _)
    · have hi : u i ∈ M := subset_adjoin k _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
      rw [← hu i]
      exact pow_mem hi _
  have hle : fieldFn k F u ≤ (separableClosure M Ω).restrictScalars k := by
    rw [fieldFn, adjoin_le_iff]
    rintro a (ha | ⟨i, rfl⟩)
    · exact mem_separableClosure_iff.2 (T3KrasnerStep.isSeparable_of_le hxM (hsep a ha))
    · exact mem_separableClosure_iff.2 (isSeparable_algebraMap
        (⟨u i, subset_adjoin k _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)⟩ : M))
  exact mem_separableClosure_iff.1 (hle hz)

end Tower

section Closure

variable {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0] [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial]
  [CompleteSpace Ω] {p : ℕ} [hp : Fact p.Prime] [CharP Ω p] {k : Subfield Ω} {m : ℕ}

/-- **The `p`-degree of `F̂_n`** (Volume 9, Lemma 7.4.12, part 1, of the handbook, which is Lemma 6.9.1, part 1, the claim `d(F_n) = d`). The closure of `F_n = F(u)` lies in the field `F̂(u)`, which is closed by fact (F1) and finite over `F̂`. So `F̂_n` is finite over `F̂`, and Lemma 6.2.1 gives `[F̂_n : F̂_n^p] = [F̂ : F̂^p]`. -/
theorem pDegree_closure_fieldFn {F : IntermediateField k Ω}
    (hFv : ∃ a ∈ F, Valued.v a ≠ 0 ∧ Valued.v a ≠ 1) {x u : Fin m → Ω} (hxF : ∀ i, x i ∈ F)
    (n : ℕ) (hu : ∀ i, u i ^ p ^ n = x i) :
    pDegree (fieldFn k F u).toSubfield.topologicalClosure p =
      pDegree F.toSubfield.topologicalClosure p := by
  classical
  set C := F.toSubfield.topologicalClosure
  set Tu := Finset.univ.image u
  set D := Subfield.closure ((C : Set Ω) ∪ Tu)
  have hFC : F.toSubfield ≤ C := Subfield.le_topologicalClosure _
  have hint : ∀ s ∈ Tu, IsIntegral C s := by
    intro s hs
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hs
    refine ⟨Polynomial.X ^ p ^ n - Polynomial.C ⟨x i, hFC (hxF i)⟩,
      Polynomial.monic_X_pow_sub_C _ (pow_ne_zero _ hp.out.ne_zero), ?_⟩
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, hu i]
    exact sub_self _
  have hCv : ∃ a ∈ C, Valued.v a ≠ 0 ∧ Valued.v a ≠ 1 :=
    let ⟨a, ha, h⟩ := hFv
    ⟨a, hFC ha, h⟩
  have hDc : IsClosed (D : Set Ω) := T3PBasisClosure.isClosed_closure_union
    (Subfield.isClosed_topologicalClosure _) hCv Tu hint
  have hCD : C ≤ D := fun a ha => Subfield.subset_closure (Or.inl ha)
  have hFnC : F.toSubfield ≤ (fieldFn k F u).toSubfield := subset_fieldFn F u
  have hCL : C ≤ (fieldFn k F u).toSubfield.topologicalClosure :=
    Subfield.topologicalClosure_minimal _
      (hFnC.trans (Subfield.le_topologicalClosure _)) (Subfield.isClosed_topologicalClosure _)
  have hLD : (fieldFn k F u).toSubfield.topologicalClosure ≤ D := by
    refine Subfield.topologicalClosure_minimal _ ?_ hDc
    rw [fieldFn, adjoin_toSubfield, Subfield.closure_le]
    rintro _ (⟨c, rfl⟩ | ha | ⟨i, rfl⟩)
    · exact hCD (hFC (F.algebraMap_mem c))
    · exact hCD (hFC ha)
    · exact Subfield.subset_closure (Or.inr (by simp [Tu]))
  have hne := relfinrank_closure_ne_zero C Tu hint
  rw [← Subfield.relfinrank_mul_relfinrank hCL hLD] at hne
  exact pDegree_eq_of_relfinrank_ne_zero hCL (left_ne_zero_of_mul hne)

end Closure

section Prop7418

variable {Ω : Type u} [Field Ω] [Valued Ω ℝ≥0] [IsAlgClosed Ω] [CompleteSpace Ω]
  [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial] {p : ℕ} [hp : Fact p.Prime] [CharP Ω p]
  {k : Subfield Ω} [IsAlgClosed k] {m : ℕ}

omit [IsAlgClosed Ω] [CompleteSpace Ω] [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial] [hp : Fact p.Prime]
  [CharP Ω p] [IsAlgClosed k] in
/-- **A value that is not trivial** (Volume 9, Theorem 7.4.19 of the handbook, which is Theorem 6.9.9). If `m > 0`, `x ∈ F^m` is nonzero and the values of `x` are free, then the valuation of `F` is not trivial. -/
theorem exists_valuation_ne_of_hasFreeValues (hm : 0 < m) {F : IntermediateField k Ω}
    {x : Fin m → Ω} (hxF : ∀ i, x i ∈ F) (hx0 : ∀ i, x i ≠ 0)
    (hx : HasFreeValues (Valued.v : Valuation Ω ℝ≥0).valuationSubring x) :
    ∃ a ∈ F, Valued.v a ≠ 0 ∧ Valued.v a ≠ 1 :=
  ⟨x ⟨0, hm⟩, hxF _, (Valuation.ne_zero_iff _).2 (hx0 _), fun h =>
    valuation_ne_one_of_hasFreeValues hm hx
      ((Valuation.isEquiv_valuation_valuationSubring _).eq_one_iff_eq_one.1 h)⟩

include hp in
/-- **HR(`F_n`) and HR(`E_n`) from a coordinate, from the form in rank one of the theorem of Knaf and Kuhlmann** (Volume 9, Theorem 7.4.19 of the handbook, which is Theorem 6.9.9, the case `d = m + 1` from the data of Proposition 7.4.15). This is `hrWith_fieldFn_of_coordinate` with `KnafKuhlmannTrivialBaseRankOne` in place of `KnafKuhlmannTrivialBase`. -/
theorem hrWith_fieldFn_of_coordinate_rankOne (hKK : KnafKuhlmannTrivialBaseRankOne.{u})
    (hP : PerturbationOfGenerators.{u})
    (hW : ringKrullDim (Valued.v : Valuation Ω ℝ≥0).valuationSubring = 1) (hm : 0 < m)
    (hk : ∀ c : k, c ≠ 0 →
      (Valued.v : Valuation Ω ℝ≥0).valuationSubring.valuation (algebraMap k Ω c) = 1)
    (hres : ∀ a ∈ (Valued.v : Valuation Ω ℝ≥0).valuationSubring, ∃ c : k,
      (Valued.v : Valuation Ω ℝ≥0).valuationSubring.valuation (a - algebraMap k Ω c) < 1)
    {F : IntermediateField k Ω} (hFfg : F.FG) {x : Fin m → Ω} (hxF : ∀ i, x i ∈ F)
    (hx0 : ∀ i, x i ≠ 0) (hx : HasFreeValues (Valued.v : Valuation Ω ℝ≥0).valuationSubring x)
    {t : Ω} (htF : t ∈ F) (hind : AlgebraicIndependent k (pairFamily x t))
    (hsep : ∀ z ∈ F, IsSeparable (adjoin k (insert t (Set.range x))) z)
    (hd : pDegree F.toSubfield.topologicalClosure p = p ^ (m + 1)) (n : ℕ) {u : Fin m → Ω}
    (hu : ∀ i, u i ^ p ^ n = x i) {Kc l : Subfield Ω}
    (hKc : (Kc : Set Ω) = closure (adjoin k (Set.range u) : Set Ω)) {b : Ω}
    (hb : IsSeparable Kc b) (hl : (l : Set Ω) = (Kc⟮b⟯ : Set Ω)) {T : Ω} {ρ : ℝ≥0}
    (hρ0 : 0 < ρ) (hρ : ∀ c : Ω, IsAlgebraic l c → ρ ≤ Valued.v (T - c))
    (hlT : closure (l⟮T⟯ : Set Ω) = closure (fieldFn k F u : Set Ω))
    {B : IntermediateField k Ω} (hFB : F ≤ B) (hBF : B ≤ fieldFn k F u)
    (hTB : T ∈ closure (B : Set Ω)) :
    ∃ y : Fin m → Ω, ∃ T' ∈ B,
      HRWith k (Valued.v : Valuation Ω ℝ≥0).valuationSubring (fieldFn k F u).toSubfield y T' ∧
      HRWith k (Valued.v : Valuation Ω ℝ≥0).valuationSubring (fieldEn p F x n)
        (fun i => y i ^ p ^ n) (T' ^ p ^ n) := by
  set v := (Valued.v : Valuation Ω ℝ≥0)
  set Fn := fieldFn k F u
  have hindu := algebraicIndependent_pairFamily_root n hind hu
  obtain ⟨T', hT'B, -, F', -, hF'H, y, hyF', -, hy0, hy, -, -, heq⟩ :=
    exists_finite_extension_hr_rankOne hKK hm hk hres hx0 hx n hu (fg_fieldFn hFfg u)
      (mem_fieldFn F u) hindu (isSeparable_fieldFn n hsep hu) hBF
      (fun i => hFB (hxF i)) (hFB htF) hKc hb hl hρ0 hρ hlT hTB
  have hFnv : ∃ a ∈ Fn, v a ≠ 0 ∧ v a ≠ 1 :=
    exists_valuation_ne_of_hasFreeValues hm (fun i => subset_fieldFn F u (hxF i)) hx0 hx
  have hFv : ∃ a ∈ F, v a ≠ 0 ∧ v a ≠ 1 := exists_valuation_ne_of_hasFreeValues hm hxF hx0 hx
  have hdn : pDegree Fn.toSubfield.topologicalClosure p = p ^ (m + 1) :=
    (pDegree_closure_fieldFn hFv hxF n hu).trans hd
  have hLH : Fn ≤ henselization v (adjoin k (insert T' (Set.range y))) := by
    rw [heq]
    exact (isHenselizationIn_henselization v Fn).le
  have hindζ : AlgebraicIndependent k (Fin.cons T' y : Fin (m + 1) → Ω) := by
    rw [algebraicIndependent_pairFamily_iff] at hindu
    refine algebraicIndependent_of_isAlgebraic hindu le_rfl fun j => ?_
    have hj : (Fin.cons t u : Fin (m + 1) → Ω) j ∈ Fn := by
      refine Fin.cases ?_ (fun i => ?_) j
      · exact subset_fieldFn F u htF
      · exact mem_fieldFn F u i
    have h1 := hLH hj
    rw [← henselization_valuationSubring v, ← Fin.range_cons] at h1
    exact (isSeparable_of_mem_henselization h1).isIntegral.isAlgebraic
  obtain ⟨y', -, h1, h2⟩ := hrWith_of_le_henselization (p := p) hP hW hm hFnv hdn (hBF hT'B)
    (fun i => hF'H (hyF' i)) hy0 hy hindζ hLH n
  rw [map_fieldFn F n hu] at h2
  exact ⟨y', T', hT'B, h1, h2⟩

include hp in
/-- **HR(`F_n`) and HR(`E_n`) from a coordinate** (Volume 9, Theorem 7.4.19 of the handbook, which is Theorem 6.9.9, the case `d = m + 1` from the data of Proposition 7.4.15). Assume the theorem of Knaf and Kuhlmann and the perturbation of generators. Let `F` be finitely generated over `k`, with `d = m + 1`, and let `F | k(x)` be separable with `t`. Let `u_i ^ p ^ n = x_i`, let `K̂_n` be the closure of `k(u)`, let `l = K̂_n(b)` with `b` separable over `K̂_n`, and let `T` have the finite distance `ρ` to the algebraic closure of `l`, such that `F̂_n` is the closure of `l(T)`. Let `B` be a field with `F ⊆ B ⊆ F_n` such that `T` lies in the closure of `B`. Then there are `y ∈ F_n^m` and `T' ∈ B` such that HR(`F_n`) holds with `(y, T')` and HR(`E_n`) holds with `(φ_n(y), φ_n(T'))`. The proof is Proposition 7.4.18 for `B`, Theorem 7.2.15 and the perturbation of generators. This is the remark after Theorem 7.4.19, which Proposition 7.4.25 uses with `B = F`. -/
theorem hrWith_fieldFn_of_coordinate (hKK : KnafKuhlmannTrivialBase.{u})
    (hP : PerturbationOfGenerators.{u})
    (hW : ringKrullDim (Valued.v : Valuation Ω ℝ≥0).valuationSubring = 1) (hm : 0 < m)
    (hk : ∀ c : k, c ≠ 0 →
      (Valued.v : Valuation Ω ℝ≥0).valuationSubring.valuation (algebraMap k Ω c) = 1)
    (hres : ∀ a ∈ (Valued.v : Valuation Ω ℝ≥0).valuationSubring, ∃ c : k,
      (Valued.v : Valuation Ω ℝ≥0).valuationSubring.valuation (a - algebraMap k Ω c) < 1)
    {F : IntermediateField k Ω} (hFfg : F.FG) {x : Fin m → Ω} (hxF : ∀ i, x i ∈ F)
    (hx0 : ∀ i, x i ≠ 0) (hx : HasFreeValues (Valued.v : Valuation Ω ℝ≥0).valuationSubring x)
    {t : Ω} (htF : t ∈ F) (hind : AlgebraicIndependent k (pairFamily x t))
    (hsep : ∀ z ∈ F, IsSeparable (adjoin k (insert t (Set.range x))) z)
    (hd : pDegree F.toSubfield.topologicalClosure p = p ^ (m + 1)) (n : ℕ) {u : Fin m → Ω}
    (hu : ∀ i, u i ^ p ^ n = x i) {Kc l : Subfield Ω}
    (hKc : (Kc : Set Ω) = closure (adjoin k (Set.range u) : Set Ω)) {b : Ω}
    (hb : IsSeparable Kc b) (hl : (l : Set Ω) = (Kc⟮b⟯ : Set Ω)) {T : Ω} {ρ : ℝ≥0}
    (hρ0 : 0 < ρ) (hρ : ∀ c : Ω, IsAlgebraic l c → ρ ≤ Valued.v (T - c))
    (hlT : closure (l⟮T⟯ : Set Ω) = closure (fieldFn k F u : Set Ω))
    {B : IntermediateField k Ω} (hFB : F ≤ B) (hBF : B ≤ fieldFn k F u)
    (hTB : T ∈ closure (B : Set Ω)) :
    ∃ y : Fin m → Ω, ∃ T' ∈ B,
      HRWith k (Valued.v : Valuation Ω ℝ≥0).valuationSubring (fieldFn k F u).toSubfield y T' ∧
      HRWith k (Valued.v : Valuation Ω ℝ≥0).valuationSubring (fieldEn p F x n)
        (fun i => y i ^ p ^ n) (T' ^ p ^ n) :=
  hrWith_fieldFn_of_coordinate_rankOne hKK.rankOne hP hW hm hk hres hFfg hxF hx0 hx htF hind hsep hd
    n hu hKc hb hl hρ0 hρ hlT hFB hBF hTB

end Prop7418

end T3BaseChangeHR

end Singularity
