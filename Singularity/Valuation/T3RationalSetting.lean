/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3RationalRoot
import Singularity.Valuation.T3RationalDense
import Singularity.Valuation.T4ClosureForm
import Singularity.Valuation.GroundFieldTrdeg

/-!
# Dense subfields of a rational complete field are in the Setting

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box B6 of the proof tree, on rational complete fields. It proves Lemma 7.4.1 of Volume 9 of the handbook (Lemma 6.11.1) in the form that Lemma 7.4.10 uses it, and the claims of Lemma 7.4.10, parts 1 and 4 (Lemma 6.11.9, parts 1 and 4), that some fields are in the Setting. A field of the Setting is here a field `E` over `k` with a valuation subring `V` such that `IsT2Data m k E V` holds. Its completion has the `p`-degree `p ^ (m + 1)` if `IsAnalyticCompletion p m V` holds. This is the condition `d = m + 1`.

## Main definitions

* `Singularity.T3RationalSetting.HasRationalValues k v m`: the valuation `v` is trivial on `k` and not trivial, the residue field is `k`, and the group of values has the rational rank `m`. A rational complete field has this property, and so has each finite extension `K(g^{1/p})` of it.
* `Singularity.T3RationalSetting.rootField k ζ y`: the field `R(y) = k(ζ, y)` inside `L = K(y)`.

## Main results

* `Singularity.T3RationalSetting.rationalRank_eq_of_hasFreeValues`: if `x_1, ..., x_m` have free values and each value has a positive power in the group that they generate, then the rational rank is `m`.
* `Singularity.T3RationalSetting.isT2Data_of_dense` and `Singularity.T3RationalSetting.isAnalyticCompletion_of_dense`: a dense subfield `E` of a complete field `F` with `HasRationalValues` is in the Setting if it is a function field of transcendence degree `m + 1`, and `F` is its completion. If `[F : F^p] = p ^ (m + 1)`, then `d(E) = m + 1`. This is Lemma 7.4.1, parts 1 and 2, for the case of Lemma 7.4.10.
* `Singularity.T3RationalSetting.isT2Data_adjoin_range` and `Singularity.T3RationalSetting.isAnalyticCompletion_adjoin_range`: Lemma 7.4.10, part 1. For a rational coordinate system `ζ` of a rational complete field `K`, the field `R = k(ζ)` is in the Setting, `K` is its completion, and `d(R) = m + 1`.
* `Singularity.T3RationalSetting.isSequentiallyComplete_root`, `Singularity.T3RationalSetting.isAnalyticRegime_root`, `Singularity.T3RationalSetting.hasRationalValues_root` and `Singularity.T3RationalSetting.denseSubfield_root`: for `L = K(y)` with `y ^ p = g₀ ∉ K^p`, the field `L` is complete, `[L : L^p] = [K : K^p]`, `L` has the residue field `k` and the same rational rank, and `R(y)` is dense in `L`.
* `Singularity.T3RationalSetting.setting_rootField`: Lemma 7.4.1 for `R(g₀^{1/p})`. The field `R(y)` is in the Setting, `L = K(y)` is its completion, and `d(R(y)) = m + 1`.
* `Singularity.T3RationalSetting.exists_mem_setting_algEquiv_root`: Lemma 7.4.10, part 4, in full. There is `g₀ ∈ R` with `v g₀ = v g` and `g₀ ∉ K^p` such that `R(g₀^{1/p})` is in the Setting with the completion `K(g₀^{1/p})` and `d = m + 1`, and `K(g^{1/p})` is isomorphic to `K(g₀^{1/p})` as a valued field over `k`.

## The proof

For a dense subfield `E` of `F`, each value of `F` is a value of `E`: if `v (x - e) < v x`, then `v e = v x`. So the valuation of `E` is not trivial, its group of values is archimedean, and `E` has rank one (`T4ClosureForm.ringKrullDim_eq_one_of_forall_pow_lt`). The residue field of `E` is `k`, since an element of value `1` is close to an element of `k`. The values `v (s_i)` that give the rational rank of `F` are values `v (e_i)` of elements of `E`. They are free, and each value has a positive power in the group that they generate. So the rational rank is `m` (`rationalRank_eq_of_hasFreeValues`). The field `F` is a completion of `E` by definition.

For `L = K(y)` with `y ^ p = g₀`, the map `u ↦ u ^ p` is an isomorphism of `L` onto `N = K^p(g₀)` with `v (u ^ p) = w u ^ p`. The field `N` is a finite dimensional subspace of `K` over `K^p`, so it is closed (`T3CompletionDegree.isClosed_submodule`). So a Cauchy sequence of `L` goes to a Cauchy sequence of `N` with a limit in `N`, and `L` is complete. The same map makes `L^p` a field isomorphic to `N`. The tower `L^p ⊆ K ⊆ L` and the tower `K^p ⊆ N ⊆ K` give `[L : L^p] = [N : K^p]^{-1} [K : K^p] [L : K] = [K : K^p]`, since `[N : K^p] = [L : K] = p`. The residue field of `L` is `k`, since `k` is perfect. An element of `L` is `P(y)` for a polynomial `P` over `K`, and an approximation of the coefficients of `P` in `R` gives an approximation of `P(y)` in `R(y)`. Each element of `R(y)` has its `p`-th power in `R`, so `R(y)` is algebraic over `R` and has the transcendence degree `m + 1`.

## The scope

* Lemma 7.4.1 is proved for the fields of Lemma 7.4.10, that is, for the dense subfields of a complete field with `HasRationalValues`. Parts 1 and 2 for a general finite extension `L'` of a field `L` of the Setting, and part 3, are not proved here.
* The field `R(g₀^{1/p})` is the subfield `rootField k ζ y` of a given field `L = K(y)` with a given valuation `w` that extends the valuation of `K`. The uniqueness of `w` (fact (R1)) is not used.
* The valuation subring of a dense subfield is given by a valuation equivalent to the restriction of `v`. The algebra structure over `k` is given with the condition `IsScalarTower`. One such structure is `algebraValuationSubring`.
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it, and it does not prove a part of a proof of it.

## References

* The handbook, Volume 9, Section 7.4: Lemma 7.4.1, parts 1 and 2, and Lemma 7.4.10, parts 1 and 4.
* The handbook, Volume 9, Section 6.11: Lemma 6.11.1 and Lemma 6.11.9, parts 1 and 4.
* The handbook, Volume 9, Section 7.2: facts (F1) and (F4).
-/

open scoped NNReal Topology

open IntermediateField Module Polynomial

namespace Singularity

namespace T3RationalSetting

open T1DescentAssembly T2Assembly T3Assembly T3StepCriterion T3InseparableBase T3RationalComplete

/-! ### Fields with the values of the Setting -/

section Values

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

variable (k) in
/-- **The values of the Setting.** The valuation `v` is trivial on `k` and is not trivial on `F`, the residue field is `k`, and there are `m` elements `s_i` with nonzero free values such that each nonzero value has a positive power in the group that the `v (s_i)` generate. The last condition says that the group of values has the rational rank `m`. A rational complete field of rational rank `m` has these properties (`hasRationalValues_of_isRationalCompleteField`). -/
def HasRationalValues (v : Valuation F ℝ≥0) (m : ℕ) : Prop :=
  (∀ c : k, c ≠ 0 → v (algebraMap k F c) = 1) ∧ (∃ x : F, v x ≠ 0 ∧ v x ≠ 1) ∧
    (∀ x : F, v x = 1 → ∃ c : k, v (x - algebraMap k F c) < 1) ∧
    ∃ s : Fin m → F, (∀ i, v (s i) ≠ 0) ∧ (∀ a : Fin m → ℤ, ∏ i, v (s i) ^ a i = 1 → a = 0) ∧
      ∀ x : F, x ≠ 0 → ∃ n : ℕ, 0 < n ∧ ∃ a : Fin m → ℤ, v x ^ n = ∏ i, v (s i) ^ a i

/-- **A rational complete field has the values of the Setting.** The elements `s_i` are the entries `X_i` of a rational coordinate system. -/
theorem hasRationalValues_of_isRationalCompleteField {v : Valuation F ℝ≥0} {m : ℕ}
    (h : IsRationalCompleteField k v m) : HasRationalValues k v m := by
  obtain ⟨h1, h2, -, h4, ζ, ⟨-, -, h0, hfree, -⟩, hpow⟩ := h
  exact ⟨h1, h2, h4, fun i => ζ i.succ, h0, hfree, hpow⟩

end Values

/-! ### The rational rank from free values -/

section RationalRank

variable {K : Type*} [Field K]

/-- **The additive value of a Laurent monomial.** -/
theorem addValue_prod_zpow (V : ValuationSubring K) {m : ℕ} (u : Fin m → Kˣ) (a : Fin m → ℤ) :
    addValue V (∏ i, u i ^ a i) = ∑ i, a i • addValue V (u i) := by
  classical
  have key : ∀ s : Finset (Fin m),
      addValue V (∏ i ∈ s, u i ^ a i) = ∑ i ∈ s, a i • addValue V (u i) := by
    intro s
    refine Finset.induction_on s (by simp [addValue_one]) ?_
    intro j s hj ih
    rw [Finset.prod_insert hj, Finset.sum_insert hj, addValue_mul, addValue_zpow, ih]
  exact key Finset.univ

/-- **Equal additive values.** Two units have the same additive value if and only if they have the same value. -/
theorem addValue_eq_iff (V : ValuationSubring K) (u u' : Kˣ) :
    addValue V u = addValue V u' ↔ V.valuation u = V.valuation u' := by
  unfold addValue
  rw [EmbeddingLike.apply_eq_iff_eq, Units.ext_iff]
  rfl

/-- **The rational rank from free values.** Let `x_1, ..., x_m` be nonzero elements with free values, and let each nonzero element `u` have a power `u ^ n`, `n > 0`, with the value of a Laurent monomial in `x`. Then the rational rank of `V` is `m`. -/
theorem rationalRank_eq_of_hasFreeValues (V : ValuationSubring K) {m : ℕ} {x : Fin m → K}
    (hx0 : ∀ i, x i ≠ 0) (hfree : HasFreeValues V x)
    (hpow : ∀ u : K, u ≠ 0 → ∃ n : ℕ, 0 < n ∧ ∃ a : Fin m → ℤ,
      V.valuation u ^ n = V.valuation (laurentMonomial x a)) :
    rationalRank V = m := by
  set g : Fin m → Additive V.ValueGroupˣ := fun i => addValue V (Units.mk0 (x i) (hx0 i))
    with hg
  have hli : LinearIndependent ℤ g := (hasFreeValues_iff' hx0).mp hfree
  set S := Submodule.span ℤ (Set.range g)
  have hS : Module.rank ℤ S = m := by
    rw [rank_span hli]
    have h := Cardinal.mk_range_eq_of_injective hli.injective
    rw [Cardinal.mk_fin, Cardinal.lift_natCast] at h
    simpa using h
  have hQ : Module.rank ℤ (Additive V.ValueGroupˣ ⧸ S) = 0 := by
    rw [rank_eq_zero_iff]
    intro q
    obtain ⟨γ, rfl⟩ := Submodule.Quotient.mk_surjective S q
    obtain ⟨u, rfl⟩ := addValue_surjective γ
    obtain ⟨n, hn, a, ha⟩ := hpow u u.ne_zero
    refine ⟨n, by exact_mod_cast hn.ne', ?_⟩
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    have h : (n : ℤ) • addValue V u = ∑ i, a i • g i := by
      rw [← addValue_zpow, hg, ← addValue_prod_zpow, addValue_eq_iff]
      simpa [laurentMonomial] using ha
    rw [h]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  rw [rationalRank_eq_rank_int, ← rank_quotient_add_rank_of_isDomain S, hQ, hS, zero_add]

end RationalRank

/-! ### Dense subfields: Lemma 7.4.1, parts 1 and 2 -/

section Dense

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {v : Valuation F ℝ≥0}
  {E : IntermediateField k F}

/-- **Values of a dense subfield.** Each nonzero value of `F` is a value of a dense subfield `E`. -/
theorem exists_mem_valuation_eq (hE : DenseSubfield v E.toSubfield) {x : F} (hx : v x ≠ 0) :
    ∃ e : E, v e = v x := by
  obtain ⟨c, hc, hxc⟩ := hE x x ((Valuation.ne_zero_iff v).mp hx)
  refine ⟨⟨c, hc⟩, Valuation.map_eq_of_sub_lt v ?_⟩
  rw [Valuation.map_sub_swap]
  exact hxc

omit [Algebra k F] in
/-- **The valuation subring is a `k`-algebra.** If `v` is trivial on `k`, then `k` maps into the valuation subring of the restriction of `v` to `E`. -/
theorem algebraMap_mem_valuationSubring [Algebra k F] {E : IntermediateField k F}
    (hk : ∀ c : k, c ≠ 0 → v (algebraMap k F c) = 1) (c : k) :
    algebraMap k E c ∈ (v.comap (algebraMap E F)).valuationSubring := by
  rw [Valuation.mem_valuationSubring_iff, Valuation.comap_apply, ← IsScalarTower.algebraMap_apply]
  by_cases hc : c = 0
  · simp [hc]
  · exact (hk c hc).le

/-- **The algebra structure of the valuation subring.** One structure of a `k`-algebra on the valuation subring of the restriction of `v` to `E`. It satisfies `IsScalarTower` (`isScalarTower_valuationSubring`). -/
@[instance_reducible]
noncomputable def algebraValuationSubring (hk : ∀ c : k, c ≠ 0 → v (algebraMap k F c) = 1) :
    Algebra k (v.comap (algebraMap E F)).valuationSubring :=
  ((algebraMap k E).codRestrict (v.comap (algebraMap E F)).valuationSubring
    (algebraMap_mem_valuationSubring hk)).toAlgebra

theorem isScalarTower_valuationSubring (hk : ∀ c : k, c ≠ 0 → v (algebraMap k F c) = 1) :
    letI := algebraValuationSubring (E := E) hk
    IsScalarTower k (v.comap (algebraMap E F)).valuationSubring E :=
  letI := algebraValuationSubring (E := E) hk
  IsScalarTower.of_algebraMap_eq fun _ => rfl

variable {V : ValuationSubring E}

/-- **Lemma 7.4.1, parts 1 and 2, for a dense subfield.** Volume 9, Lemma 7.4.1 of the handbook (Lemma 6.11.1), in the case of Lemma 7.4.10. Let `v` have the values of the Setting on `F` (`HasRationalValues`), and let `E` be a dense subfield of `F` over `k` that is a function field of transcendence degree `m + 1`. Let `V` be the valuation subring of `E` of a valuation equivalent to the restriction of `v`. Then `(E, V)` has the data of the Setting: `V` has rank one, the residue field `k` and the rational rank `m`. -/
theorem isT2Data_of_dense [Algebra k V] [IsScalarTower k V E] {m : ℕ}
    (hv : HasRationalValues k v m) (hE : DenseSubfield v E.toSubfield)
    (hV : (v.comap (algebraMap E F)).IsEquiv V.valuation) (hfun : IsFunctionField k E)
    (htr : Algebra.trdeg k E = (m + 1 : ℕ)) : IsT2Data m k E V := by
  obtain ⟨-, ⟨x, hx0, hx1⟩, hres, s, hs0, hfree, hpow⟩ := hv
  have hlt : ∀ a b : E, V.valuation a < V.valuation b ↔ v a < v b := fun a b => hV.lt_iff_lt.symm
  have heq : ∀ a b : E, V.valuation a = V.valuation b ↔ v a = v b := fun a b => hV.eq_iff.symm
  choose e he using fun i => exists_mem_valuation_eq hE (hs0 i)
  have he0 : ∀ i, e i ≠ 0 := fun i h => hs0 i (by rw [← he i, h, ZeroMemClass.coe_zero, map_zero])
  have hvlm : ∀ a : Fin m → ℤ, v ((laurentMonomial e a : E) : F) = ∏ i, v (s i) ^ a i := by
    intro a
    rw [show ((laurentMonomial e a : E) : F) = algebraMap E F (laurentMonomial e a) from rfl,
      laurentMonomial, map_prod, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_zpow₀, map_zpow₀]
    exact congrArg (· ^ a i) (he i)
  refine ⟨hfun, htr, ?_, ?_, ?_⟩
  · obtain ⟨q, hq0, hq1⟩ : ∃ q : F, q ≠ 0 ∧ v q < 1 := by
      rcases lt_or_gt_of_ne hx1 with h | h
      · exact ⟨x, (Valuation.ne_zero_iff v).mp hx0, h⟩
      · refine ⟨x⁻¹, inv_ne_zero ((Valuation.ne_zero_iff v).mp hx0), ?_⟩
        rw [map_inv₀]
        exact inv_lt_one_of_one_lt₀ h
    obtain ⟨q', hq'⟩ := exists_mem_valuation_eq hE ((Valuation.ne_zero_iff v).mpr hq0)
    refine T4ClosureForm.ringKrullDim_eq_one_of_forall_pow_lt V (fun a b ha hb => ?_) (q := q')
      ?_ ?_
    · have ha' : v a < 1 := by
        have h := (hlt a 1).mp (by rwa [map_one])
        simpa using h
      have hb' : 0 < v b := by
        rw [pos_iff_ne_zero, Valuation.ne_zero_iff]
        exact fun h => hb (Subtype.ext h)
      obtain ⟨n, hn⟩ := NNReal.exists_pow_lt_of_lt_one hb' ha'
      refine ⟨n, ?_⟩
      rw [← map_pow]
      exact (hlt _ _).mpr (by simpa using hn)
    · intro h
      rw [h, ZeroMemClass.coe_zero, map_zero] at hq'
      exact (Valuation.ne_zero_iff v).mpr hq0 hq'.symm
    · rw [← map_one V.valuation]
      exact (hlt _ _).mpr (by simpa [hq'] using hq1)
  · intro r
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective r
    by_cases ha : V.valuation (a : E) < 1
    · refine ⟨0, ?_⟩
      rw [map_zero, eq_comm, IsLocalRing.residue_eq_zero_iff]
      exact (ValuationSubring.valuation_lt_one_iff V a).mpr ha
    · have ha1 : V.valuation (a : E) = 1 := le_antisymm (V.valuation_le_one a) (not_lt.mp ha)
      have hva : v ((a : E) : F) = 1 := by
        have h := (heq a 1).mp (by rw [ha1, map_one])
        simpa using h
      obtain ⟨c, hc⟩ := hres _ hva
      refine ⟨c, ?_⟩
      have hcoe : ((a - algebraMap k V c : V) : E) = (a : E) - algebraMap k E c := by
        rw [IsScalarTower.algebraMap_apply k V E c]
        rfl
      have hmem : a - algebraMap k V c ∈ IsLocalRing.maximalIdeal V := by
        refine (ValuationSubring.valuation_lt_one_iff V _).mpr ?_
        rw [hcoe, ← map_one V.valuation]
        refine (hlt _ _).mpr ?_
        simpa using hc
      exact (Ideal.Quotient.eq.mpr hmem).symm
  · refine rationalRank_eq_of_hasFreeValues V he0 (fun a ha => ?_) (fun u hu => ?_)
    · apply hfree a
      rw [← hvlm a]
      have h := (heq _ 1).mp (by rw [ha, map_one])
      simpa using h
    · obtain ⟨n, hn, a, ha⟩ := hpow (u : F) (by simpa using hu)
      refine ⟨n, hn, a, ?_⟩
      rw [← map_pow]
      refine (heq _ _).mpr ?_
      rw [hvlm]
      simpa using ha

/-- **Lemma 7.4.1, part 1, for a dense subfield.** Volume 9, Lemma 7.4.1, part 1, of the handbook (Lemma 6.11.1, part 1), in the case of Lemma 7.4.10. Let `F` be complete for `v`, let `E` be a dense subfield, and let `V` be the valuation subring of `E` of a valuation equivalent to the restriction of `v`. Then `F` is a completion of `E`. If `[F : F^p] = p ^ (m + 1)`, then `IsAnalyticCompletion p m V` holds, that is, `d(E) = m + 1`. -/
theorem isAnalyticCompletion_of_dense {p m : ℕ} (hE : DenseSubfield v E.toSubfield)
    (hV : (v.comap (algebraMap E F)).IsEquiv V.valuation) (hcomp : IsSequentiallyComplete v)
    (hdeg : IsAnalyticRegime F p m) : IsAnalyticCompletion p m V :=
  ⟨F, inferInstance, inferInstance, v, hV, hcomp, fun z y hy => by
    obtain ⟨c, hc, hzc⟩ := hE z y hy
    exact ⟨c, ⟨⟨c, hc⟩, rfl⟩, hzc⟩, hdeg⟩

end Dense

/-! ### Lemma 7.4.10, part 1 -/

section PartOne

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- **The transcendence degree of `k(ζ)`.** If `ζ_1, ..., ζ_n` are algebraically independent over `k`, then `trdeg_k k(ζ) = n`. -/
theorem trdeg_adjoin_range {n : ℕ} {ζ : Fin n → K} (hζ : AlgebraicIndependent k ζ) :
    Algebra.trdeg k (adjoin k (Set.range ζ)) = n := by
  have h := (isTranscendenceBasis_adjoinRangeElem hζ).lift_cardinalMk_eq_trdeg
  rw [Cardinal.mk_fin] at h
  simpa using h.symm

/-- **A field generated by finitely many elements is a function field.** -/
theorem isFunctionField_adjoin {s : Set K} (hs : s.Finite) : IsFunctionField k (adjoin k s) :=
  IntermediateField.fg_top_iff.mpr
    (IntermediateField.essFiniteType_iff.mpr (fg_adjoin_of_finite hs))

variable {v : Valuation K ℝ≥0} {m : ℕ} {ζ : Fin (m + 1) → K}
  {V : ValuationSubring (adjoin k (Set.range ζ))}

/-- **Lemma 7.4.10, part 1: `R` is in the Setting.** Volume 9, Lemma 7.4.10, part 1, of the handbook (Lemma 6.11.9, part 1). Let `K` be a rational complete field of rational rank `m` over `k`, and let `ζ` be a rational coordinate system of `K`. Let `V` be the valuation subring of `R = k(ζ)` of a valuation equivalent to the restriction of `v`. Then `(R, V)` has the data of the Setting with the rational rank `m`. -/
theorem isT2Data_adjoin_range [Algebra k V] [IsScalarTower k V (adjoin k (Set.range ζ))]
    (hK : IsRationalCompleteField k v m) (hζ : IsRationalCoordinateSystem k v ⊤ ζ)
    (hV : (v.comap (algebraMap (adjoin k (Set.range ζ)) K)).IsEquiv V.valuation) :
    IsT2Data m k (adjoin k (Set.range ζ)) V :=
  isT2Data_of_dense (hasRationalValues_of_isRationalCompleteField hK)
    (T3RationalDense.denseSubfield_comap_top_iff.mp hζ.2.2.2.2) hV
    (isFunctionField_adjoin (Set.finite_range ζ)) (trdeg_adjoin_range hζ.2.1)

/-- **Lemma 7.4.10, part 1: the completion of `R`.** Volume 9, Lemma 7.4.10, part 1, of the handbook (Lemma 6.11.9, part 1). In the situation of `isT2Data_adjoin_range`, let `[K : K^p] = p ^ (m + 1)`. Then `K` is a completion of `R = k(ζ)`, and `d(R) = m + 1`. The first claim of part 1, that `ζ` is a `p`-basis, is `IsRationalCoordinateSystem.isPBasisFamily`. -/
theorem isAnalyticCompletion_adjoin_range {p : ℕ} (hK : IsRationalCompleteField k v m)
    (hdeg : IsAnalyticRegime K p m) (hζ : IsRationalCoordinateSystem k v ⊤ ζ)
    (hV : (v.comap (algebraMap (adjoin k (Set.range ζ)) K)).IsEquiv V.valuation) :
    IsAnalyticCompletion p m V :=
  isAnalyticCompletion_of_dense (T3RationalDense.denseSubfield_comap_top_iff.mp hζ.2.2.2.2) hV
    hK.2.2.1 hdeg

end PartOne

/-! ### The field `K(g₀^{1/p})` -/

section Complete

variable {K : Type*} [Field K] [Valued K ℝ≥0] [(Valued.v : Valuation K ℝ≥0).IsNontrivial]

/-- **Completeness gives sequential completeness.** For a valued field of rank one that is complete, each Cauchy sequence for the valuation has a limit. This is the converse of `T3RationalDense.completeSpace_of_isSequentiallyComplete`. -/
theorem isSequentiallyComplete_of_completeSpace [CompleteSpace K] :
    IsSequentiallyComplete (Valued.v : Valuation K ℝ≥0) := by
  let := T3CompletionDegree.rankOne (Valued.v : Valuation K ℝ≥0)
  let := Valued.toNormedField K ℝ≥0
  intro a ha
  have hc : CauchySeq a := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨N, hN⟩ := ha (Real.toNNReal ε) (Real.toNNReal_pos.mpr hε)
    refine ⟨N, fun i hi j hj => ?_⟩
    rw [dist_eq_norm, T3CompletionDegree.norm_eq]
    exact Real.lt_toNNReal_iff_coe_lt.mp (hN i j hi hj)
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨x, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hx ε (by exact_mod_cast hε)
  refine ⟨N, fun i hi => ?_⟩
  have h := hN i hi
  rw [dist_eq_norm, T3CompletionDegree.norm_eq] at h
  exact_mod_cast h

end Complete

section Root

variable {K : Type*} [Field K] {p : ℕ} [hp : Fact p.Prime] [CharP K p]

omit hp [CharP K p] in
/-- **The field `K^p(s)` as an intermediate field.** The field `K^p(s)` of `pthPowerAdjoin` is the field that `s` generates over `K^p`. -/
theorem adjoin_toSubfield_eq_pthPowerAdjoin (s : K) :
    (IntermediateField.adjoin (pthPowers K p) {s}).toSubfield = pthPowerAdjoin p s := by
  rw [IntermediateField.adjoin_toSubfield]
  refine le_antisymm (Subfield.closure_le.mpr (Set.union_subset ?_ ?_)) ?_
  · rintro _ ⟨a, rfl⟩
    exact pthPowers_le_pthPowerAdjoin p s a.2
  · rintro _ rfl
    exact self_mem_pthPowerAdjoin p _
  · refine pthPowerAdjoin_le (Subfield.subset_closure (Or.inr rfl)) fun x =>
      Subfield.subset_closure (Or.inl ⟨⟨x ^ p, pow_mem_pthPowers p x⟩, rfl⟩)

/-- **The degree of `K^p(s)` over `K^p`.** If `s ∉ K^p`, then `[K^p(s) : K^p] = p`. -/
theorem finrank_adjoin_pthPowers {s : K} (hs : s ∉ pthPowers K p) :
    finrank (pthPowers K p) (IntermediateField.adjoin (pthPowers K p) {s}) = p := by
  have hint : IsIntegral (pthPowers K p) s := T3StepRankOne.isIntegral_pthPowers (p := p) s
  have hirr : Irreducible (X ^ p - C (⟨s ^ p, pow_mem_pthPowers p s⟩ : pthPowers K p)) := by
    refine X_pow_sub_C_irreducible_of_prime hp.out fun b hb => hs ?_
    have h : (b : K) = s := by
      refine frobenius_inj K p ?_
      rw [frobenius_def, frobenius_def]
      have h1 := congrArg Subtype.val hb
      simpa using h1
    rw [← h]
    exact b.2
  have hroot : aeval s (X ^ p - C (⟨s ^ p, pow_mem_pthPowers p s⟩ : pthPowers K p)) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C]
    exact sub_self _
  rw [IntermediateField.adjoin.finrank hint,
    ← minpoly.eq_of_irreducible_of_monic hirr hroot (monic_X_pow_sub_C _ hp.out.ne_zero),
    natDegree_X_pow_sub_C]

variable {L : Type*} [Field L] [Algebra K L] {g₀ : K} {y : L}
  (hy : y ^ p = algebraMap K L g₀) (hgen : IntermediateField.adjoin K {y} = ⊤)
  (hg₀ : g₀ ∉ pthPowers K p)

include hy hgen hg₀

omit [CharP K p] in
/-- **The degree of `K(y)`.** If `y ^ p = g₀` with `g₀ ∉ K^p` and `L = K(y)`, then `[L : K] = p`. -/
theorem finrank_root : finrank K L = p := by
  have hg : ∀ b : K, b ^ p ≠ g₀ := fun b hb => hg₀ (hb ▸ pow_mem_pthPowers p b)
  have hint : IsIntegral K y := IsIntegral.of_pow hp.out.pos (by rw [hy]; exact isIntegral_algebraMap)
  have hroot : aeval y (X ^ p - C g₀) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C, hy, sub_self]
  rw [← IntermediateField.finrank_top', ← hgen, IntermediateField.adjoin.finrank hint,
    ← minpoly.eq_of_irreducible_of_monic (irreducible_X_pow_sub_C p hg) hroot
      (monic_X_pow_sub_C _ hp.out.ne_zero), natDegree_X_pow_sub_C]

/-- **The `p`-degree of `K(y)`.** Volume 9, Lemma 7.4.1, part 2, of the handbook (Lemma 6.11.1, part 2), the last claim, for `L = K(y)` with `y ^ p = g₀ ∉ K^p`. If `[K : K^p] = p ^ (m + 1)`, then `[L : L^p] = p ^ (m + 1)`. -/
theorem isAnalyticRegime_root {m : ℕ} (hdeg : IsAnalyticRegime K p m) :
    IsAnalyticRegime L p m := by
  have : CharP L p := charP_of_algebra (F := K)
  set h := pow_mem_range_algebraMap hgen ⟨g₀, hy.symm⟩ with hh
  have hle : pthPowers L p ≤ (algebraMap K L).fieldRange := by
    refine Subfield.closure_le.mpr ?_
    rintro _ ⟨u, rfl⟩
    obtain ⟨a, ha⟩ := h u
    exact ⟨a, ha⟩
  let e := (algebraMap K L).rangeRestrictFieldEquiv
  let ψ : pthPowers L p →+* K := e.symm.toRingHom.comp (Subfield.inclusion hle)
  have hψ : ∀ a, algebraMap K L (ψ a) = a := fun a =>
    congrArg Subtype.val (e.apply_symm_apply (Subfield.inclusion hle a))
  let : Algebra (pthPowers L p) K := ψ.toAlgebra
  have : IsScalarTower (pthPowers L p) K L :=
    IsScalarTower.of_algebraMap_eq fun a => (hψ a).symm
  set N : IntermediateField (pthPowers K p) K := IntermediateField.adjoin (pthPowers K p) {g₀}
  have hψφ : ∀ u : L, ψ ⟨u ^ p, pow_mem_pthPowers p u⟩ = frobeniusToBase p h u := fun u =>
    (algebraMap K L).injective (by rw [hψ, algebraMap_frobeniusToBase])
  have hrange : ∀ c : K, c ∈ N ↔ ∃ a, ψ a = c := by
    intro c
    rw [← IntermediateField.mem_toSubfield, adjoin_toSubfield_eq_pthPowerAdjoin,
      ← fieldRange_frobeniusToBase h hy hgen, RingHom.mem_fieldRange]
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨_, hψφ u⟩
    · rintro ⟨a, rfl⟩
      obtain ⟨u, hu⟩ : ∃ u : L, u ^ p = a := by
        have ha := a.2
        rw [← SetLike.mem_coe, T3CompletionDegree.coe_pthPowers_eq_range] at ha
        exact ha
      refine ⟨u, ?_⟩
      rw [← hψφ u]
      congr 1
      exact Subtype.ext hu
  let i : pthPowers L p ≃+* N := RingEquiv.ofBijective
    ({ toFun := fun a => ⟨ψ a, (hrange _).mpr ⟨a, rfl⟩⟩
       map_one' := Subtype.ext (map_one ψ)
       map_mul' := fun a b => Subtype.ext (map_mul ψ a b)
       map_zero' := Subtype.ext (map_zero ψ)
       map_add' := fun a b => Subtype.ext (map_add ψ a b) } : pthPowers L p →+* N)
    ⟨fun a b hab => ψ.injective (congrArg Subtype.val hab), fun c => by
      obtain ⟨a, ha⟩ := (hrange c).mp c.2
      exact ⟨a, Subtype.ext ha⟩⟩
  have hc : (algebraMap N K).comp i.toRingHom =
      (RingEquiv.refl K).toRingHom.comp (algebraMap (pthPowers L p) K) := by
    ext a
    rfl
  have h1 : finrank (pthPowers L p) K = finrank N K :=
    Algebra.finrank_eq_of_equiv_equiv i (RingEquiv.refl K) hc
  have h2 := Module.finrank_mul_finrank (pthPowers L p) K L
  have h3 := Module.finrank_mul_finrank (pthPowers K p) N K
  rw [finrank_adjoin_pthPowers hg₀] at h3
  rw [IsAnalyticRegime, ← h2, h1, finrank_root hy hgen hg₀, mul_comm]
  rw [IsAnalyticRegime, ← h3] at hdeg
  exact hdeg

variable [Valued K ℝ≥0] [(Valued.v : Valuation K ℝ≥0).IsNontrivial] {w : Valuation L ℝ≥0}
  (hw : ∀ a, w (algebraMap K L a) = Valued.v a)

include hw

omit hg₀ in
/-- **`K(y)` is complete.** Volume 9, fact (F1) of Section 7.2 of the handbook, for `L = K(y)` with `y ^ p = g₀ ∉ K^p`. Let `K` be complete of rank one with `[K : K^p]` finite, and let `w` extend the valuation of `K`. Then `L` is sequentially complete for `w`. -/
theorem isSequentiallyComplete_root [CompleteSpace K] [FiniteDimensional (pthPowers K p) K] :
    IsSequentiallyComplete w := by
  have : CharP L p := charP_of_algebra (F := K)
  have hp0 := hp.out.ne_zero
  set h := pow_mem_range_algebraMap hgen ⟨g₀, hy.symm⟩ with hh
  set φ := frobeniusToBase p h with hφdef
  have hφ : ∀ u, Valued.v (φ u) = w u ^ p := valuation_frobeniusToBase hw h
  set N : IntermediateField (pthPowers K p) K := IntermediateField.adjoin (pthPowers K p) {g₀}
  have hNφ : ∀ c : K, c ∈ N ↔ ∃ u, φ u = c := by
    intro c
    rw [← IntermediateField.mem_toSubfield, adjoin_toSubfield_eq_pthPowerAdjoin,
      ← fieldRange_frobeniusToBase h hy hgen, RingHom.mem_fieldRange]
  have hclosed : IsClosed ((N.toSubalgebra.toSubmodule : Submodule (pthPowers K p) K) : Set K) :=
    T3CompletionDegree.isClosed_submodule _
  intro a ha
  obtain ⟨c, hc⟩ := isSequentiallyComplete_of_completeSpace (K := K) (fun n => φ (a n))
    fun ε hε => by
      obtain ⟨N₀, hN₀⟩ := ha (min 1 ε) (lt_min one_pos hε)
      refine ⟨N₀, fun i j hi hj => ?_⟩
      have hij := hN₀ i j hi hj
      rw [← map_sub, hφ]
      calc w (a i - a j) ^ p ≤ w (a i - a j) :=
            pow_le_of_le_one zero_le ((hij.trans_le (min_le_left _ _)).le) hp0
        _ < ε := hij.trans_le (min_le_right _ _)
  have hcN : c ∈ N := by
    let := T3CompletionDegree.rankOne (Valued.v : Valuation K ℝ≥0)
    let := Valued.toNormedField K ℝ≥0
    have htend : Filter.Tendsto (fun n => φ (a n)) Filter.atTop (𝓝 c) := by
      refine Metric.tendsto_atTop.mpr fun ε hε => ?_
      obtain ⟨N₀, hN₀⟩ := hc (Real.toNNReal ε) (Real.toNNReal_pos.mpr hε)
      refine ⟨N₀, fun n hn => ?_⟩
      rw [dist_eq_norm, T3CompletionDegree.norm_eq]
      exact Real.lt_toNNReal_iff_coe_lt.mp (hN₀ n hn)
    exact hclosed.mem_of_tendsto htend (Filter.Eventually.of_forall fun n => (hNφ _).mpr ⟨a n, rfl⟩)
  obtain ⟨x, rfl⟩ := (hNφ c).mp hcN
  refine ⟨x, fun ε hε => ?_⟩
  obtain ⟨N₀, hN₀⟩ := hc (ε ^ p) (pow_pos hε p)
  refine ⟨N₀, fun n hn => ?_⟩
  have h' := hN₀ n hn
  rw [← map_sub, hφ] at h'
  exact (pow_lt_pow_iff hp0).mp h'

omit hg₀ [(Valued.v : Valuation K ℝ≥0).IsNontrivial] in
/-- **`K(y)` has the values of the Setting.** Volume 9, Lemma 7.4.1, part 2, of the handbook (Lemma 6.11.1, part 2), for `L = K(y)` with `y ^ p = g₀`. If `K` has the values of the Setting over a perfect field `k`, then so has `L` with a valuation `w` that extends the valuation of `K`. The residue field stays `k` because `k` is perfect, and the values of `L` have their `p`-th powers in the values of `K`. -/
theorem hasRationalValues_root {k : Type*} [Field k] [ExpChar k p] [PerfectRing k p] [Algebra k K]
    [Algebra k L] [IsScalarTower k K L] {m : ℕ}
    (hK : HasRationalValues k (Valued.v : Valuation K ℝ≥0) m) : HasRationalValues k w m := by
  have : CharP L p := charP_of_algebra (F := K)
  have hp0 := hp.out.ne_zero
  set h := pow_mem_range_algebraMap hgen ⟨g₀, hy.symm⟩ with hh
  set φ := frobeniusToBase p h with hφdef
  have hφ : ∀ u, Valued.v (φ u) = w u ^ p := valuation_frobeniusToBase hw h
  obtain ⟨hk, ⟨x, hx0, hx1⟩, hres, s, hs0, hfree, hpow⟩ := hK
  refine ⟨fun c hc => ?_, ⟨algebraMap K L x, by rwa [hw], by rwa [hw]⟩, fun u hu => ?_,
    algebraMap K L ∘ s, fun i => by simpa [hw] using hs0 i,
    fun a ha => hfree a (by simpa [hw] using ha), fun u hu => ?_⟩
  · rw [IsScalarTower.algebraMap_apply k K L, hw]
    exact hk c hc
  · have h1 : Valued.v (φ u) = 1 := by rw [hφ, hu, one_pow]
    obtain ⟨c, hc⟩ := hres _ h1
    obtain ⟨d, rfl⟩ := surjective_frobenius k p c
    refine ⟨d, ?_⟩
    have h2 : φ (u - algebraMap k L d) = φ u - algebraMap k K (frobenius k p d) := by
      rw [map_sub, IsScalarTower.algebraMap_apply k K L, hφdef, frobeniusToBase_algebraMap,
        frobenius_def, map_pow]
    rw [← pow_lt_pow_iff hp0, one_pow, ← hφ, h2]
    exact hc
  · have hu' : φ u ≠ 0 := (map_ne_zero φ).mpr hu
    obtain ⟨n, hn, a, ha⟩ := hpow _ hu'
    refine ⟨p * n, Nat.mul_pos hp.out.pos hn, a, ?_⟩
    rw [pow_mul, ← hφ, ha]
    simp [hw]

omit [CharP K p] in
/-- **Lemma 7.4.1, part 1, for `K(y)`.** Volume 9, Lemma 7.4.1, part 1, of the handbook (Lemma 6.11.1, part 1), for `M = K(y)` with `y ^ p = g₀`. Let `R` be a dense subfield of `K`, and let `R'` be a subfield of `L` that contains `R` and `y`. Then `R'` is dense in `L`. -/
theorem denseSubfield_root {R : Subfield K} (hR : DenseSubfield (Valued.v : Valuation K ℝ≥0) R)
    {R' : Subfield L} (hRR' : ∀ r ∈ R, algebraMap K L r ∈ R') (hyR' : y ∈ R') :
    DenseSubfield w R' := by
  have hint : IsIntegral K y := IsIntegral.of_pow hp.out.pos (by rw [hy]; exact isIntegral_algebraMap)
  have hg0 : g₀ ≠ 0 := fun h => hg₀ (h ▸ zero_mem _)
  have hy0 : w y ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    rintro rfl
    rw [zero_pow hp.out.ne_zero, eq_comm, map_eq_zero] at hy
    exact hg0 hy
  intro z t ht
  have hwt : w t ≠ 0 := (Valuation.ne_zero_iff w).mpr ht
  have hz : z ∈ Algebra.adjoin K {y} := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic, hgen]
    trivial
  rw [Algebra.adjoin_singleton_eq_range_aeval, AlgHom.mem_range] at hz
  obtain ⟨P, rfl⟩ := hz
  have hcoef : ∀ i : ℕ, ∃ c ∈ R, Valued.v (P.coeff i - c) * w y ^ i < w t := by
    intro i
    have hε : 0 < w t / w y ^ i :=
      div_pos (pos_iff_ne_zero.mpr hwt) (pow_pos (pos_iff_ne_zero.mpr hy0) i)
    obtain ⟨e, he0, he⟩ := exists_ne_zero_valuation_lt (K := K) hε
    obtain ⟨c, hc, hce⟩ := hR (P.coeff i) e he0
    refine ⟨c, hc, ?_⟩
    calc Valued.v (P.coeff i - c) * w y ^ i < (w t / w y ^ i) * w y ^ i :=
          mul_lt_mul_of_pos_right (hce.trans he) (pow_pos (pos_iff_ne_zero.mpr hy0) i)
      _ = w t := div_mul_cancel₀ _ (pow_ne_zero _ hy0)
  choose c hcR hc using hcoef
  refine ⟨∑ i ∈ Finset.range (P.natDegree + 1), algebraMap K L (c i) * y ^ i,
    sum_mem fun i _ => mul_mem (hRR' _ (hcR i)) (pow_mem hyR' i), ?_⟩
  rw [aeval_eq_sum_range, ← Finset.sum_sub_distrib]
  refine Valuation.map_sum_lt w hwt fun i _ => ?_
  rw [Algebra.smul_def, ← sub_mul, ← map_sub, map_mul, map_pow, hw]
  exact hc i

end Root

/-! ### Lemma 7.4.10, part 4 -/

section PartFour

universe u

variable (k : Type*) [Field k] {K L : Type u} [Field K] [Algebra k K] [Field L] [Algebra K L]
  [Algebra k L] [IsScalarTower k K L] {m : ℕ}

/-- **The field `R(y)`.** For `ζ : Fin (m + 1) → K` and `y ∈ L`, the field `k(ζ, y)` inside `L`. For a rational coordinate system `ζ` and `y = g₀^{1/p}` with `g₀ ∈ R = k(ζ)`, it is the field `R(g₀^{1/p})` of Lemma 7.4.10, part 4. -/
def rootField (ζ : Fin (m + 1) → K) (y : L) : IntermediateField k L :=
  adjoin k (insert y (Set.range (algebraMap K L ∘ ζ)))

variable {k}

/-- **The image of `k(ζ)` in `L`.** The map `K → L` maps `k(ζ)` into `k(ζ)`. -/
theorem algebraMap_mem_adjoin {ι : Type*} {ζ : ι → K} {a : K} (ha : a ∈ adjoin k (Set.range ζ)) :
    algebraMap K L a ∈ adjoin k (Set.range (algebraMap K L ∘ ζ)) := by
  have h := IntermediateField.adjoin_map k (Set.range ζ) (IsScalarTower.toAlgHom k K L)
  rw [← Set.range_comp] at h
  have h' : (adjoin k (Set.range ζ)).map (IsScalarTower.toAlgHom k K L) =
      adjoin k (Set.range (algebraMap K L ∘ ζ)) := h
  rw [← h']
  exact ⟨a, ha, rfl⟩

/-- **The transcendence degree of `R(y)`.** Let `ζ` be algebraically independent over `k`, let `g₀ ∈ k(ζ)` and `y ^ p = g₀`. Then `trdeg_k R(y) = m + 1`, since each element of `R(y)` has its `p`-th power in `k(ζ)`. -/
theorem trdeg_rootField {p : ℕ} [hp : Fact p.Prime] [CharP K p] {ζ : Fin (m + 1) → K}
    (hζ : AlgebraicIndependent k ζ) {g₀ : K} (hg₀R : g₀ ∈ adjoin k (Set.range ζ)) {y : L}
    (hy : y ^ p = algebraMap K L g₀) : Algebra.trdeg k (rootField k ζ y) = (m + 1 : ℕ) := by
  have : CharP L p := charP_of_algebra (F := K)
  set R' := rootField k ζ y
  set S₀ := adjoin k (Set.range (algebraMap K L ∘ ζ))
  have hpow : ∀ z ∈ R', z ^ p ∈ S₀ := by
    intro z hz
    induction hz using IntermediateField.adjoin_induction with
    | mem x hx =>
      rcases hx with rfl | ⟨i, rfl⟩
      · rw [hy]
        exact algebraMap_mem_adjoin hg₀R
      · exact pow_mem (subset_adjoin k (Set.range (algebraMap K L ∘ ζ)) ⟨i, rfl⟩) p
    | algebraMap c =>
      rw [← map_pow]
      exact S₀.algebraMap_mem _
    | add x y _ _ hx hy =>
      rw [add_pow_char]
      exact add_mem hx hy
    | inv x _ hx =>
      rw [inv_pow]
      exact inv_mem hx
    | mul x y _ _ hx hy =>
      rw [mul_pow]
      exact mul_mem hx hy
  let x : Fin (m + 1) → R' := fun i => ⟨algebraMap K L (ζ i),
    subset_adjoin k _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)⟩
  have hx : AlgebraicIndependent k x :=
    AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom k R' L)
      (hζ.map' (f := IsScalarTower.toAlgHom k K L) (algebraMap K L).injective)
  set S := adjoin k (Set.range x)
  have hS : S.map (IsScalarTower.toAlgHom k R' L) = S₀ := by
    have h := IntermediateField.adjoin_map k (Set.range x) (IsScalarTower.toAlgHom k R' L)
    rw [← Set.range_comp] at h
    exact h
  have halg : Algebra.IsAlgebraic S R' := by
    refine ⟨fun z => ?_⟩
    have hz : (z : L) ^ p ∈ S.map (IsScalarTower.toAlgHom k R' L) := by
      rw [hS]
      exact hpow z z.2
    obtain ⟨s, hs, hsz⟩ := (IntermediateField.mem_map _).mp hz
    have hsz' : s = z ^ p := Subtype.ext hsz
    refine IsAlgebraic.of_pow hp.out.pos ?_
    rw [← hsz']
    exact isAlgebraic_algebraMap (⟨s, hs⟩ : S)
  have : FaithfulSMul k S :=
    (faithfulSMul_iff_algebraMap_injective k S).mpr (algebraMap k S).injective
  have : FaithfulSMul S R' :=
    (faithfulSMul_iff_algebraMap_injective S R').mpr (algebraMap S R').injective
  have h := trdeg_add_eq (R := k) (S := S) (A := R')
  rw [trdeg_eq_zero (R := S) (A := R'), add_zero] at h
  rw [← h]
  exact trdeg_adjoin_range hx

variable [Valued K ℝ≥0] [(Valued.v : Valuation K ℝ≥0).IsNontrivial] [CompleteSpace K]
  {p : ℕ} [hp : Fact p.Prime] [CharP K p]

/-- **Lemma 7.4.10, part 4: `R(g₀^{1/p})` is in the Setting.** Volume 9, Lemma 7.4.10, part 4, of the handbook (Lemma 6.11.9, part 4), the claims on `R(g₀^{1/p})`, with Lemma 7.4.1, parts 1 and 2 (Lemma 6.11.1, parts 1 and 2). Let `K` be a rational complete field of rational rank `m` over a perfect field `k` with `[K : K^p] = p ^ (m + 1)`, let `ζ` be a rational coordinate system, and let `g₀ ∈ R = k(ζ)` with `g₀ ∉ K^p`. Let `L = K(y)` with `y ^ p = g₀`, with a valuation `w` that extends the valuation of `K`. Let `V` be the valuation subring of `R(y)` of a valuation equivalent to the restriction of `w`. Then `R(y)` is in the Setting with the rational rank `m`, `L` is complete, `R(y)` is dense in `L`, and `[L : L^p] = p ^ (m + 1)`. So `L` is the completion of `R(y)`, and `d(R(y)) = m + 1`. -/
theorem setting_rootField [ExpChar k p] [PerfectRing k p]
    (hK : IsRationalCompleteField k (Valued.v : Valuation K ℝ≥0) m) (hdeg : IsAnalyticRegime K p m)
    {ζ : Fin (m + 1) → K} (hζ : IsRationalCoordinateSystem k (Valued.v : Valuation K ℝ≥0) ⊤ ζ)
    {g₀ : K} (hg₀R : g₀ ∈ adjoin k (Set.range ζ)) (hg₀ : g₀ ∉ pthPowers K p) {y : L}
    (hy : y ^ p = algebraMap K L g₀) (hgen : IntermediateField.adjoin K {y} = ⊤)
    {w : Valuation L ℝ≥0} (hw : ∀ a, w (algebraMap K L a) = Valued.v a)
    {V : ValuationSubring (rootField k ζ y)} [Algebra k V] [IsScalarTower k V (rootField k ζ y)]
    (hV : (w.comap (algebraMap (rootField k ζ y) L)).IsEquiv V.valuation) :
    IsT2Data m k (rootField k ζ y) V ∧ IsAnalyticCompletion p m V ∧ IsSequentiallyComplete w ∧
      DenseSubfield w (rootField k ζ y).toSubfield ∧ IsAnalyticRegime L p m := by
  have hp0 : finrank (pthPowers K p) K ≠ 0 := by
    rw [hdeg]
    exact pow_ne_zero _ hp.out.ne_zero
  have : FiniteDimensional (pthPowers K p) K := Module.finite_of_finrank_pos (Nat.pos_of_ne_zero hp0)
  have hcomp : IsSequentiallyComplete w := isSequentiallyComplete_root hy hgen hw
  have hdeg' : IsAnalyticRegime L p m := isAnalyticRegime_root hy hgen hg₀ hdeg
  have hdense : DenseSubfield w (rootField k ζ y).toSubfield := by
    refine denseSubfield_root hy hgen hg₀ hw
      (T3RationalDense.denseSubfield_comap_top_iff.mp hζ.2.2.2.2) (fun r hr => ?_)
      (subset_adjoin k _ (Set.mem_insert y _))
    exact adjoin.mono k _ _ (Set.subset_insert _ _) (algebraMap_mem_adjoin hr)
  have hvals : HasRationalValues k w m :=
    hasRationalValues_root hy hgen hw (hasRationalValues_of_isRationalCompleteField hK)
  refine ⟨isT2Data_of_dense hvals hdense hV
    (isFunctionField_adjoin ((Set.finite_range _).insert y)) (trdeg_rootField hζ.2.1 hg₀R hy),
    isAnalyticCompletion_of_dense hdense hV hcomp hdeg', hcomp, hdense, hdeg'⟩

/-- **Lemma 7.4.10, part 4.** Volume 9, Lemma 7.4.10, part 4, of the handbook (Lemma 6.11.9, part 4), in full. Let `K` be a rational complete field of rational rank `m` over a perfect field `k` with `[K : K^p] = p ^ (m + 1)`, let `ζ` be a rational coordinate system, put `R = k(ζ)`, and let `g ∉ M_j = K^p(ζ_i : i ≠ j)`. Then there is `g₀ ∈ R` with `v g₀ = v g` and `g₀ ∉ K^p` with two properties. First, for each field `L' = K(y₀)` with `y₀ ^ p = g₀` and a valuation `w'` that extends the valuation of `K`, the field `R(y₀)` is in the Setting, its completion is `L'`, and `d(R(y₀)) = m + 1` (`setting_rootField`). Second, for each field `L = K(y)` with `y ^ p = g` and such a valuation `w`, there is an isomorphism `σ : L → L'` of valued fields over `k` with `σ y = y₀`. -/
theorem exists_mem_setting_algEquiv_root [ExpChar k p] [PerfectRing k p]
    (hK : IsRationalCompleteField k (Valued.v : Valuation K ℝ≥0) m) (hdeg : IsAnalyticRegime K p m)
    {ζ : Fin (m + 1) → K} (hζ : IsRationalCoordinateSystem k (Valued.v : Valuation K ℝ≥0) ⊤ ζ)
    {g : K} {j : Fin (m + 1)}
    (hg : g ∉ IntermediateField.adjoin (pthPowers K p) (ζ '' {j}ᶜ)) :
    ∃ g₀ ∈ adjoin k (Set.range ζ), Valued.v g₀ = Valued.v g ∧ g₀ ∉ pthPowers K p ∧
      (∀ (L' : Type u) [Field L'] [Algebra K L'] [Algebra k L'] [IsScalarTower k K L'] (y₀ : L'),
        y₀ ^ p = algebraMap K L' g₀ → IntermediateField.adjoin K {y₀} = ⊤ →
        ∀ w' : Valuation L' ℝ≥0, (∀ a, w' (algebraMap K L' a) = Valued.v a) →
        ∀ (V : ValuationSubring (rootField k ζ y₀)) [Algebra k V]
          [IsScalarTower k V (rootField k ζ y₀)],
          (w'.comap (algebraMap (rootField k ζ y₀) L')).IsEquiv V.valuation →
          IsT2Data m k (rootField k ζ y₀) V ∧ IsAnalyticCompletion p m V ∧
            IsSequentiallyComplete w' ∧ DenseSubfield w' (rootField k ζ y₀).toSubfield ∧
            IsAnalyticRegime L' p m) ∧
      ∀ (L : Type u) (L' : Type u) [Field L] [Field L'] [Algebra K L] [Algebra K L']
        [Algebra k L] [Algebra k L'] [IsScalarTower k K L] [IsScalarTower k K L'] (y : L)
        (y₀ : L'), y ^ p = algebraMap K L g → IntermediateField.adjoin K {y} = ⊤ →
        y₀ ^ p = algebraMap K L' g₀ → IntermediateField.adjoin K {y₀} = ⊤ →
        ∀ (w : Valuation L ℝ≥0) (w' : Valuation L' ℝ≥0),
          (∀ a, w (algebraMap K L a) = Valued.v a) →
          (∀ a, w' (algebraMap K L' a) = Valued.v a) →
          ∃ σ : L ≃ₐ[k] L', σ y = y₀ ∧ ∀ u, w' (σ u) = w u := by
  obtain ⟨g₀, hg₀R, hval, hgp, hiso⟩ := T3RationalRoot.exists_mem_algEquiv_root (K := K) k
    (hζ.isPBasisFamily k hdeg) hg (T3RationalDense.denseSubfield_comap_top_iff.mp hζ.2.2.2.2)
  refine ⟨g₀, hg₀R, hval, hgp, fun L' _ _ _ _ y₀ hy₀ hgen₀ w' hw' V _ _ hV => ?_, hiso⟩
  exact setting_rootField hK hdeg hζ hg₀R hgp hy₀ hgen₀ hw' hV

end PartFour

end T3RationalSetting

end Singularity
