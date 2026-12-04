/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3Hyperplane
import Singularity.Valuation.T3KrasnerStep
import Singularity.Valuation.T3FiniteConstants
import Singularity.Valuation.T3MoveCoordinate
import Singularity.Valuation.T3AbhyankarSubfield

/-!
# HR for a finite extension of `F_n`

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box B8 of the proof tree. It proves Proposition 7.4.18 of Volume 9 of the handbook (Proposition 6.9.8 in Chapter 6), with the quoted input of Lemma 7.4.17. Let `l` be finite and separable over the completion `K̂_n` of `K_n = k(u)`, and let `T` be at the distance `ρ < ∞` from the algebraic closure of `l`, with `F̂_n` the closure of `l(T)`. Let `T` lie in the closure of a field `B ⊆ F_n`. Then there are `T' ∈ B` with `ν(T' - T) > ρ`, a finite extension `F'` of `F_n` in `H = h_Ω(F_n)`, and `y ∈ F'^m` with values that are linearly independent over `ℚ`, such that `k(y, T') ⊆ F' ⊆ h_Ω(k(y, T')) = H`.

## Main results

* `Singularity.T3FiniteExtensionHR.henselization_valuationSubring`: the henselization for the valuation of the valuation ring of `ν` is the henselization for `ν`.
* `Singularity.T3FiniteExtensionHR.exists_pow_mul_lt`: the number `e` of Step 3, with `ν(a^{pe} q) > ρ`.
* `Singularity.T3FiniteExtensionHR.mulArchimedean_valuationSubring`: a valuation with values in `ℝ≥0` has an archimedean value group.
* `Singularity.T3FiniteExtensionHR.exists_finite_extension_hr`: Proposition 7.4.18.
* `Singularity.T3FiniteExtensionHR.exists_finite_extension_hr_rankOne`: Proposition 7.4.18 from `KnafKuhlmannTrivialBaseRankOne`.

## The proof

Step 1 is `T3FiniteConstants.exists_finite_constants`: it gives `β`, separable over `K_n`, with `l = K̂_n(β)` the closure of `l₀ = K_n(β)`. Step 2: `β` lies in the closure of `F_n` and is separable over `F_n`, so `β ∈ H` by the Krasner step (`T3KrasnerStep.mem_henselization_of_mem_closure`). Put `M' = F_n(β)`. Steps 3 and 4 are `T3Hyperplane.exists_isSeparable_adjoin`, with `q = t` and `a = x_1^{±1}`. Step 5 is Lemma 7.4.16 (`T3MoveCoordinate.closure_adjoin_eq`): the closure of `l(T')` is `F̂_n`, so `M = k(u, β, T')` is dense in `M'`. Step 6 is Lemma 3.52.1, part 4 (`T3KrasnerStep.henselization_eq_of_subset_closure`). Step 7 is Lemma 7.4.17 (`T3AbhyankarSubfield.exists_free_basis_henselization`), with Lemma 3.52.1, parts 1 and 2.

## The scope

* The theorem of Knaf and Kuhlmann enters as the named hypothesis `T3QuotedInputs.KnafKuhlmannTrivialBase`, through Lemma 7.4.17. It is quoted from [KK05, Theorem 3.4]. The theorem `exists_finite_extension_hr_rankOne` takes only its form in rank one, `T3QuotedInputs.KnafKuhlmannTrivialBaseRankOne`, which `T3RankOneDefectless.lean` proves.
* The field `F_n` is an intermediate field `Fn` of `Ω | k` with these properties: it is finitely generated over `k`, it contains `u`, it contains a field `B` that contains `x` and `t`, the family `(u, t)` is algebraically independent over `k`, and each element of `F_n` is separable over `k(u, t)`. For `F_n = F(u)` the last property is Lemma 7.4.12, part 5.
* The field `l` is `K̂_n(b)` with `b` separable over `K̂_n`. By the theorem of the primitive element, each field that is finite and separable over `K̂_n` has this form.
* The field `F'` is given as an intermediate field of `Ω | F_n` that is finite over `F_n`. The statement "HR(`F'`) holds with `(y, T')`" is the chain `k(y, T') ⊆ F' ⊆ h_Ω(k(y, T'))`. The step from this chain to an embedding of `F'` in `k(y, T')^h` is Lemma 7.4.12, part 3, and is not in this file.
* The valuation is `ν = Valued.v` with values in `ℝ≥0`, in the multiplicative notation. So `ν(T' - T) > ρ` is `Valued.v (T' - T) < ρ`, and `dist(T, l̃) = ρ` enters as `ρ ≤ Valued.v (T - c)` for each `c` algebraic over `l`. The condition "trivial on `k` with the residue field `k`" and the free values are stated for the valuation ring of `ν`, as in Lemma 7.4.17.
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it, and it does not prove a part of a proof of it.

## References

* The handbook, Volume 9, Section 7.4: Proposition 7.4.18, Lemmas 7.4.16 and 7.4.17, and Theorem 7.4.14.
* The handbook, Volume 9, Section 6.9: Proposition 6.9.8, Lemmas 6.9.6 and 6.9.7.
* The handbook, Volume 9, Section 3.45: Lemma 3.45.11. Section 3.52: Lemma 3.52.1.
* [KK05] H. Knaf and F.-V. Kuhlmann, Abhyankar places admit local uniformization in any characteristic, Theorem 3.4.
-/

open IntermediateField
open scoped NNReal

namespace Singularity

namespace T3FiniteExtensionHR

open T1DescentAssembly T3QuotedInputs T3SeparableTower

universe u

section Henselization

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] {Γ₀ : Type*}
  [LinearOrderedCommGroupWithZero Γ₀]

/-- The henselization for the valuation of the valuation ring of `w` is the henselization for `w`. -/
theorem henselization_valuationSubring (w : Valuation Ω Γ₀) (E : IntermediateField K Ω) :
    henselization w.valuationSubring.valuation E = henselization w E := by
  simp only [henselization, ValuationSubring.valuationSubring_valuation]

end Henselization

/-- **The number `e` of Step 3.** Let `v a < 1` and `0 < ρ`. Then there is `e` with `v (a^{pe} q) < ρ`. -/
theorem exists_pow_mul_lt {a q ρ : ℝ≥0} (ha : a < 1) (hρ : 0 < ρ) {p : ℕ} (hp : 0 < p) :
    ∃ e : ℕ, a ^ (p * e) * q < ρ := by
  have hq1 : 0 < q + 1 := add_pos_of_nonneg_of_pos zero_le one_pos
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hρ hq1) ha
  refine ⟨N, lt_of_le_of_lt ?_ ((lt_div_iff₀ hq1).1 hN)⟩
  exact mul_le_mul (pow_le_pow_of_le_one zero_le ha.le (Nat.le_mul_of_pos_left N hp))
    (le_add_of_nonneg_right zero_le_one) zero_le zero_le

/-- **A valuation with values in `ℝ≥0` has an archimedean value group.** The value group of the valuation ring of `v` has the order of the values of `v` (`Valuation.isEquiv_valuation_valuationSubring`), and `ℝ≥0` is archimedean. The valuation can be trivial. -/
theorem mulArchimedean_valuationSubring {K : Type*} [Field K] (v : Valuation K ℝ≥0) :
    MulArchimedean v.valuationSubring.ValueGroupˣ := by
  have he := Valuation.isEquiv_valuation_valuationSubring v
  refine ⟨fun g h hh => ?_⟩
  obtain ⟨a, ha⟩ := v.valuationSubring.valuation_surjective (g : v.valuationSubring.ValueGroup)
  obtain ⟨b, hb⟩ := v.valuationSubring.valuation_surjective (h : v.valuationSubring.ValueGroup)
  have hb1 : v 1 < v b := by
    rw [he.lt_iff_lt, map_one, hb, ← Units.val_one, Units.val_lt_val]
    exact hh
  rw [map_one] at hb1
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (v a) hb1
  have hle : v a ≤ v (b ^ n) := by
    rw [map_pow]
    exact hn.le
  rw [he.le_iff_le, map_pow, ha, hb, ← Units.val_pow_eq_pow_val, Units.val_le_val] at hle
  exact ⟨n, hle⟩

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] [Valued Ω ℝ≥0] [IsAlgClosed Ω]
  [CompleteSpace Ω] [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial] [IsAlgClosed k]
  {p : ℕ} [hp : Fact p.Prime] [CharP k p] {m : ℕ}

/-- **HR for a finite extension of `F_n`, from the form in rank one of the theorem of Knaf and Kuhlmann** (Volume 9, Proposition 7.4.18 of the handbook, which is Proposition 6.9.8). This is `exists_finite_extension_hr` with `KnafKuhlmannTrivialBaseRankOne` in place of `KnafKuhlmannTrivialBase`. The valuation has values in `ℝ≥0`, so its value group is archimedean (`mulArchimedean_valuationSubring`), and Lemma 7.4.17 needs the theorem of Knaf and Kuhlmann only in this case. -/
theorem exists_finite_extension_hr_rankOne (hKK : KnafKuhlmannTrivialBaseRankOne.{u}) (hm : 0 < m)
    (hk : ∀ c : k, c ≠ 0 →
      (Valued.v : Valuation Ω ℝ≥0).valuationSubring.valuation (algebraMap k Ω c) = 1)
    (hres : ∀ a ∈ (Valued.v : Valuation Ω ℝ≥0).valuationSubring, ∃ c : k,
      (Valued.v : Valuation Ω ℝ≥0).valuationSubring.valuation (a - algebraMap k Ω c) < 1)
    {x u : Fin m → Ω} (hx0 : ∀ i, x i ≠ 0)
    (hx : HasFreeValues (Valued.v : Valuation Ω ℝ≥0).valuationSubring x) (n : ℕ)
    (hu : ∀ i, u i ^ p ^ n = x i) {Fn B : IntermediateField k Ω} (hfg : Fn.FG)
    (huF : ∀ i, u i ∈ Fn) {t : Ω} (hind : AlgebraicIndependent k (pairFamily u t))
    (hsep : ∀ z ∈ Fn, IsSeparable (adjoin k (insert t (Set.range u))) z) (hBF : B ≤ Fn)
    (hxB : ∀ i, x i ∈ B) (htB : t ∈ B) {Kc l : Subfield Ω}
    (hKc : (Kc : Set Ω) = closure (adjoin k (Set.range u) : Set Ω)) {b : Ω}
    (hb : IsSeparable Kc b) (hl : (l : Set Ω) = (Kc⟮b⟯ : Set Ω)) {T : Ω} {ρ : ℝ≥0}
    (hρ0 : 0 < ρ) (hρ : ∀ c : Ω, IsAlgebraic l c → ρ ≤ Valued.v (T - c))
    (hlT : closure (l⟮T⟯ : Set Ω) = closure (Fn : Set Ω)) (hTB : T ∈ closure (B : Set Ω)) :
    ∃ T' ∈ B, Valued.v (T' - T) < ρ ∧ ∃ F' : IntermediateField Fn Ω, FiniteDimensional Fn F' ∧
      F'.restrictScalars k ≤ henselization (Valued.v : Valuation Ω ℝ≥0) Fn ∧
      ∃ y : Fin m → Ω, (∀ i, y i ∈ F') ∧ AlgebraicIndependent k y ∧ (∀ i, y i ≠ 0) ∧
        HasFreeValues (Valued.v : Valuation Ω ℝ≥0).valuationSubring y ∧
        adjoin k (insert T' (Set.range y)) ≤ F'.restrictScalars k ∧
        F'.restrictScalars k ≤
          henselization (Valued.v : Valuation Ω ℝ≥0) (adjoin k (insert T' (Set.range y))) ∧
        henselization (Valued.v : Valuation Ω ℝ≥0) (adjoin k (insert T' (Set.range y))) =
          henselization (Valued.v : Valuation Ω ℝ≥0) Fn := by
  classical
  set v : Valuation Ω ℝ≥0 := Valued.v with hv
  -- A coordinate `x_{i₀}` with a value that is not `0`.
  obtain ⟨i₀⟩ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hv1 : v (x i₀) ≠ 1 := fun h => by
    have h0 := hx (Pi.single i₀ 1) (by
      rw [laurentMonomial_single]
      exact (Valuation.isEquiv_valuation_valuationSubring v).eq_one_iff_eq_one.1 h)
    simpa using congrFun h0 i₀
  have hv0 : v (x i₀) ≠ 0 := (Valuation.ne_zero_iff _).2 (hx0 i₀)
  have hxKn : x i₀ ∈ adjoin k (Set.range u) := by
    rw [← hu i₀]
    exact pow_mem (subset_adjoin k (Set.range u) ⟨i₀, rfl⟩) _
  -- Step 1: the field `l₀ = K_n(β)`.
  have hK₀Kc : (adjoin k (Set.range u)).toSubfield ≤ Kc := fun z hz => by
    rw [← SetLike.mem_coe, hKc]
    exact subset_closure hz
  obtain ⟨β, hβ, hβb, hβcl⟩ := T3FiniteConstants.exists_finite_constants hK₀Kc
    (by rw [hKc]; exact isClosed_closure) ⟨x i₀, hK₀Kc hxKn, hv0, hv1⟩ hKc.le hb
  have hβKn : IsSeparable (adjoin k (Set.range u)) β := hβ
  -- Step 2: `β` lies in `H = h(F_n)`.
  have hlFn : (l : Set Ω) ⊆ closure (Fn : Set Ω) := fun z hz => by
    rw [← hlT]
    exact subset_closure ((l⟮T⟯).algebraMap_mem ⟨z, hz⟩)
  have hβl : β ∈ (l : Set Ω) := by
    rw [hl, ← hβb]
    exact mem_adjoin_simple_self _ β
  have hKnFn : adjoin k (Set.range u) ≤ Fn := adjoin_le_iff.2 (Set.range_subset_iff.2 huF)
  have hβFn : IsSeparable Fn β := T3KrasnerStep.isSeparable_of_le hKnFn hβKn
  have hβH : β ∈ henselization v Fn :=
    T3KrasnerStep.mem_henselization_of_mem_closure hβFn (hlFn hβl)
  -- The field `M' = F_n(β)`.
  obtain ⟨M', hM'⟩ : ∃ M' : IntermediateField k Ω, M' = (adjoin Fn {β}).restrictScalars k :=
    ⟨_, rfl⟩
  have hFnM' : Fn ≤ M' := fun z hz => by
    rw [hM']
    exact (adjoin Fn {β}).algebraMap_mem ⟨z, hz⟩
  have hβM' : β ∈ M' := by
    rw [hM']
    exact mem_adjoin_simple_self Fn β
  have hM'fg : M'.FG := by
    rw [hM', restrictScalars_adjoin, adjoin_union, adjoin_self]
    exact fg_sup hfg (by simpa using fg_adjoin_finset (F := k) ({β} : Finset Ω))
  have hM'H : M' ≤ henselization v Fn := fun z hz => by
    rw [hM'] at hz
    exact (adjoin_simple_le_iff (K := extendScalars
      (isHenselizationIn_henselization v Fn).le)).2 hβH hz
  have hM'cl : (M' : Set Ω) ⊆ closure (Fn : Set Ω) := fun z hz => by
    rw [hM'] at hz
    have hle : (adjoin Fn {β}).toSubfield ≤ Fn.toSubfield.topologicalClosure := by
      rw [adjoin_toSubfield]
      refine Subfield.closure_le.2 (Set.union_subset ?_ ?_)
      · rintro _ ⟨w, rfl⟩
        exact Subfield.le_topologicalClosure _ w.2
      · rintro _ rfl
        exact hlFn hβl
    exact hle hz
  -- Steps 3 and 4: the choice of `T'`.
  have hKnE : adjoin k (Set.range u) ≤ adjoin k (insert t (Set.range u)) :=
    adjoin.mono _ _ _ (Set.subset_insert _ _)
  have hM'sep : ∀ z ∈ M', IsSeparable (adjoin k (insert t (Set.range u))) z := by
    intro z hz
    rw [hM'] at hz
    have hle : (adjoin Fn {β}).toSubfield ≤
        (separableClosure (adjoin k (insert t (Set.range u))) Ω).toSubfield := by
      rw [adjoin_toSubfield]
      refine Subfield.closure_le.2 (Set.union_subset ?_ ?_)
      · rintro _ ⟨w, rfl⟩
        exact hsep w w.2
      · rintro _ rfl
        exact T3KrasnerStep.isSeparable_of_le hKnE hβKn
    exact hle hz
  obtain ⟨a, haB, ha0, ha1⟩ : ∃ a ∈ B, a ≠ 0 ∧ v a < 1 := by
    rcases lt_or_gt_of_ne hv1 with h | h
    · exact ⟨x i₀, hxB i₀, hx0 i₀, h⟩
    · refine ⟨(x i₀)⁻¹, inv_mem (hxB i₀), inv_ne_zero (hx0 i₀), ?_⟩
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ h
  obtain ⟨T₀, hT₀B, hT₀⟩ := T3KrasnerStep.isApprox_iff_mem_closure.2 hTB ρ hρ0
  rw [Valuation.map_sub_swap] at hT₀
  obtain ⟨e, he⟩ := exists_pow_mul_lt (q := v t) ha1 hρ0 hp.out.pos
  obtain ⟨T', hT', hindT', hsepT'⟩ := T3Hyperplane.exists_isSeparable_adjoin (p := p) M' hM'fg
    (fun i => hFnM' (huF i)) (hFnM' (hBF htB)) hind hM'sep (hFnM' (hBF hT₀B))
    (hFnM' (hBF haB)) ha0 e
  have hT'B : T' ∈ B := by
    rcases hT' with rfl | rfl
    · exact hT₀B
    · exact add_mem hT₀B (mul_mem (pow_mem haB _) htB)
  have hT'T : v (T' - T) < ρ := by
    rcases hT' with rfl | rfl
    · exact hT₀
    · rw [show T₀ + a ^ (p * e) * t - T = (T₀ - T) + a ^ (p * e) * t by ring]
      refine Valuation.map_add_lt v hT₀ ?_
      rw [map_mul, map_pow]
      exact he
  -- Step 5: the field `M = k(u, β, T')` is dense in `M'`.
  obtain ⟨M, hM⟩ : ∃ M : IntermediateField k Ω,
      M = adjoin k (insert T' (Set.range u ∪ {β})) := ⟨_, rfl⟩
  have hl₀M : adjoin k (Set.range u ∪ {β}) ≤ M := by
    rw [hM]
    exact adjoin.mono _ _ _ (Set.subset_insert _ _)
  have hT'M : T' ∈ M := by
    rw [hM]
    exact subset_adjoin k _ (Set.mem_insert _ _)
  have hβM : β ∈ M := hl₀M (subset_adjoin k _ (Set.mem_union_right _ rfl))
  have hKnM : adjoin k (Set.range u) ≤ M :=
    (adjoin.mono _ _ _ Set.subset_union_left).trans hl₀M
  have hEM : adjoin k (insert T' (Set.range u)) ≤ M := by
    rw [hM]
    exact adjoin.mono _ _ _ (Set.insert_subset_insert Set.subset_union_left)
  have hMM' : M ≤ M' := by
    rw [hM, adjoin_le_iff]
    refine Set.insert_subset (hFnM' (hBF hT'B)) (Set.union_subset ?_ ?_)
    · rintro _ ⟨i, rfl⟩
      exact hFnM' (huF i)
    · rintro _ rfl
      exact hβM'
  have hdense : (M' : Set Ω) ⊆ closure (M : Set Ω) := by
    set C : Subfield Ω := M.toSubfield.topologicalClosure
    have hlC : (l : Set Ω) ⊆ C := by
      rw [hl, ← hβcl]
      refine closure_mono ?_
      have hle : ((adjoin k (Set.range u)).toSubfield⟮β⟯).toSubfield ≤ M.toSubfield := by
        rw [adjoin_toSubfield]
        refine Subfield.closure_le.2 (Set.union_subset ?_ ?_)
        · rintro _ ⟨w, rfl⟩
          exact hKnM w.2
        · rintro _ rfl
          exact hβM
      exact hle
    have hle : (l⟮T'⟯).toSubfield ≤ C := by
      rw [adjoin_toSubfield]
      refine Subfield.closure_le.2 (Set.union_subset ?_ ?_)
      · rintro _ ⟨w, rfl⟩
        exact hlC w.2
      · rintro _ rfl
        exact Subfield.le_topologicalClosure _ hT'M
    have hT'cl : T' ∈ closure (l⟮T⟯ : Set Ω) := by
      rw [hlT]
      exact subset_closure (hBF hT'B)
    have hcl := T3MoveCoordinate.closure_adjoin_eq hρ hT'T hT'cl
    rw [hlT] at hcl
    intro z hz
    have hz' : z ∈ closure (l⟮T'⟯ : Set Ω) := by
      rw [hcl]
      exact hM'cl hz
    exact closure_minimal hle (Subfield.isClosed_topologicalClosure _) hz'
  -- Step 6: `h(M') = h(M)`.
  obtain ⟨hM'M, hhM'M⟩ := T3KrasnerStep.henselization_eq_of_subset_closure hMM'
    (fun z hz => T3KrasnerStep.isSeparable_of_le hEM (hsepT' z hz)) hdense
  -- Step 7: the generators `y`.
  have : FiniteDimensional (adjoin k (Set.range u)) (adjoin (adjoin k (Set.range u)) {β}) :=
    adjoin.finiteDimensional hβKn.isIntegral
  have := mulArchimedean_valuationSubring v
  obtain ⟨y, hyl, hyind, hy0, hyf, hyh⟩ :=
    T3AbhyankarSubfield.exists_free_basis_henselization_rankOne hKK v.valuationSubring hk hres
      hx0 hx hp.out.ne_zero n hu (adjoin (adjoin k (Set.range u)) {β})
  have hl₀ : (adjoin (adjoin k (Set.range u)) {β}).restrictScalars k =
      adjoin k (Set.range u ∪ {β}) := adjoin_adjoin_left _ _ _
  have hyM : ∀ i, y i ∈ M := fun i => by
    have h := hyl i
    change y i ∈ (adjoin (adjoin k (Set.range u)) {β}).restrictScalars k at h
    rw [hl₀] at h
    exact hl₀M h
  have hYM : adjoin k (insert T' (Set.range y)) ≤ M := by
    rw [adjoin_le_iff]
    exact Set.insert_subset hT'M (Set.range_subset_iff.2 hyM)
  have hhy : henselization v (adjoin k (Set.range y)) ≤
      henselization v (adjoin k (insert T' (Set.range y))) :=
    (isHenselizationIn_henselization v _).le_of_isHenselianIn _
      (isHenselizationIn_henselization v _).isHenselianIn
      ((adjoin.mono _ _ _ (Set.subset_insert _ _)).trans (isHenselizationIn_henselization v _).le)
  have hl₀Y : adjoin k (Set.range u ∪ {β}) ≤
      henselization v (adjoin k (insert T' (Set.range y))) := fun z hz => by
    rw [← hl₀] at hz
    have h := hyh z hz
    rw [henselization_valuationSubring] at h
    exact hhy h
  have hMY : M ≤ henselization v (adjoin k (insert T' (Set.range y))) := by
    rw [hM, adjoin_le_iff]
    refine Set.insert_subset ((isHenselizationIn_henselization v _).le
      (subset_adjoin k _ (Set.mem_insert _ _))) ?_
    exact fun z hz => hl₀Y (subset_adjoin k _ hz)
  have hhM := T3KrasnerStep.henselization_eq_of_le_of_le v hYM hMY
  have hhM' := T3KrasnerStep.henselization_eq_of_le_of_le v hFnM' hM'H
  refine ⟨T', hT'B, hT'T, adjoin Fn {β}, adjoin.finiteDimensional hβFn.isIntegral, ?_, y,
    fun i => ?_, hyind, hy0, hyf, ?_, ?_, ?_⟩
  · rw [← hM']
    exact hM'H
  · have h := hMM' (hyM i)
    rw [hM'] at h
    exact h
  · rw [← hM']
    exact hYM.trans hMM'
  · rw [← hM']
    exact hM'M.trans hhM.le
  · rw [← hhM, ← hhM'M, hhM']

/-- **HR for a finite extension of `F_n`** (Volume 9, Proposition 7.4.18 of the handbook, which is Proposition 6.9.8). Assume the theorem of Knaf and Kuhlmann `KnafKuhlmannTrivialBase`. Let the valuation be trivial on `k` with the residue field `k`, let `x ∈ Ω^m` be nonzero with free values, `m ≥ 1`, and let `u_i ^ p ^ n = x_i`. Let `F_n` be finitely generated over `k`, with `u ∈ F_n`, with `(u, t)` algebraically independent over `k` and `F_n` separable over `k(u, t)`. Let `B ⊆ F_n` contain `x` and `t`. Let `K̂_n` be the closure of `K_n = k(u)`, let `l = K̂_n(b)` with `b` separable over `K̂_n`, and let `ρ ≤ v (T - c)` for each `c` algebraic over `l`, with `0 < ρ`. Let `F̂_n` be the closure of `l(T)`, and let `T` lie in the closure of `B`. Then there are `T' ∈ B` with `v (T' - T) < ρ`, a field `F'` finite over `F_n` with `F' ⊆ h(F_n)`, and `y ∈ F'^m`, algebraically independent over `k`, nonzero with free values, such that `k(y, T') ⊆ F' ⊆ h(k(y, T')) = h(F_n)`. -/
theorem exists_finite_extension_hr (hKK : KnafKuhlmannTrivialBase.{u}) (hm : 0 < m)
    (hk : ∀ c : k, c ≠ 0 →
      (Valued.v : Valuation Ω ℝ≥0).valuationSubring.valuation (algebraMap k Ω c) = 1)
    (hres : ∀ a ∈ (Valued.v : Valuation Ω ℝ≥0).valuationSubring, ∃ c : k,
      (Valued.v : Valuation Ω ℝ≥0).valuationSubring.valuation (a - algebraMap k Ω c) < 1)
    {x u : Fin m → Ω} (hx0 : ∀ i, x i ≠ 0)
    (hx : HasFreeValues (Valued.v : Valuation Ω ℝ≥0).valuationSubring x) (n : ℕ)
    (hu : ∀ i, u i ^ p ^ n = x i) {Fn B : IntermediateField k Ω} (hfg : Fn.FG)
    (huF : ∀ i, u i ∈ Fn) {t : Ω} (hind : AlgebraicIndependent k (pairFamily u t))
    (hsep : ∀ z ∈ Fn, IsSeparable (adjoin k (insert t (Set.range u))) z) (hBF : B ≤ Fn)
    (hxB : ∀ i, x i ∈ B) (htB : t ∈ B) {Kc l : Subfield Ω}
    (hKc : (Kc : Set Ω) = closure (adjoin k (Set.range u) : Set Ω)) {b : Ω}
    (hb : IsSeparable Kc b) (hl : (l : Set Ω) = (Kc⟮b⟯ : Set Ω)) {T : Ω} {ρ : ℝ≥0}
    (hρ0 : 0 < ρ) (hρ : ∀ c : Ω, IsAlgebraic l c → ρ ≤ Valued.v (T - c))
    (hlT : closure (l⟮T⟯ : Set Ω) = closure (Fn : Set Ω)) (hTB : T ∈ closure (B : Set Ω)) :
    ∃ T' ∈ B, Valued.v (T' - T) < ρ ∧ ∃ F' : IntermediateField Fn Ω, FiniteDimensional Fn F' ∧
      F'.restrictScalars k ≤ henselization (Valued.v : Valuation Ω ℝ≥0) Fn ∧
      ∃ y : Fin m → Ω, (∀ i, y i ∈ F') ∧ AlgebraicIndependent k y ∧ (∀ i, y i ≠ 0) ∧
        HasFreeValues (Valued.v : Valuation Ω ℝ≥0).valuationSubring y ∧
        adjoin k (insert T' (Set.range y)) ≤ F'.restrictScalars k ∧
        F'.restrictScalars k ≤
          henselization (Valued.v : Valuation Ω ℝ≥0) (adjoin k (insert T' (Set.range y))) ∧
        henselization (Valued.v : Valuation Ω ℝ≥0) (adjoin k (insert T' (Set.range y))) =
          henselization (Valued.v : Valuation Ω ℝ≥0) Fn :=
  exists_finite_extension_hr_rankOne hKK.rankOne hm hk hres hx0 hx n hu hfg huF hind hsep hBF hxB
    htB hKc hb hl hρ0 hρ hlT hTB

end T3FiniteExtensionHR

end Singularity
