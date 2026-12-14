/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3BaseChangeHR
import Singularity.Valuation.T3SplitDisc

/-!
# HR after a purely inseparable extension of the base, from the theorem of Temkin

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box B8 of the proof tree. It proves Theorem 7.4.19 of Volume 9 of the handbook (Theorem 6.9.9 in Chapter 6) in the case `d = m + 1`. Let `F` be finitely generated over `k` with `[F̂ : F̂^p] = p ^ (m + 1)`, let `x ∈ F^m` be nonzero with values that are linearly independent over `ℚ`, and let `F` be separable over `k(x, t)`. Then there is `n₀` such that for each `n ≥ n₀` HR(`F_n`) and HR(`E_n`) hold, where `F_n = F(x^{1/p^n})` and `E_n = K.F^{p^n}`.

## Main results

* `Singularity.T3BaseChangeSplit.hrWith_fieldFn_of_temkinOver`: Theorem 7.4.19 (Theorem 6.9.9), the case `d = m + 1`, from the corrected statement `TemkinSplitDiscOver`.
* `Singularity.T3BaseChangeSplit.hrWith_fieldFn_of_temkin`: the same from `TemkinSplitDisc`, which is false as stated.
* `Singularity.T3BaseChangeSplit.hrWith_fieldFn_of_temkinOver_rankOne`: the same from `TemkinSplitDiscOver` and the form in rank one `KnafKuhlmannTrivialBaseRankOne` of the theorem of Knaf and Kuhlmann.
* `Singularity.T3BaseChangeSplit.exists_not_isLimit`: `F ⊄ C_x` if `d = m + 1`, by Corollary 7.2.13 (Corollary 6.8.10).
* `Singularity.T3BaseChangeSplit.coe_hatK`: the field `\hat K_n` of `T3SplitDisc` is the closure of `K_n = k(u)`.
* `Singularity.T3BaseChangeSplit.exists_primitive`: the theorem of the primitive element for `l = \hat K_n(B)`.
* `Singularity.T3BaseChangeSplit.exists_distance`: the finite distance `ρ = dist(T, \tilde l)`.

## The proof

The proof follows the case `d = m + 1` of the proof of Theorem 7.4.19. Corollary 7.2.13 gives `F ⊄ C_x` (`exists_not_isLimit`). Proposition 7.4.15 (`T3SplitDisc.exists_splitDisc_over`, with `k ⊆ K = k(x)`) gives `n₀`, and for `n ≥ n₀` a finite set `B` and a coordinate `T` with `\hat F_n` the closure of `l(T)`, where `l = \hat K_n(B)`. The theorem of the primitive element gives `l = \hat K_n(b)` (`exists_primitive`), and `T` has a finite distance `ρ` to the algebraic closure of `l` (`exists_distance`). The field `\hat K_n` is the closure of `k(u)` (`coe_hatK`), and the closure of `l(T)` is the closure of `F_n`. Then `T3BaseChangeHR.hrWith_fieldFn_of_coordinate` with `B = F_n` gives HR(`F_n`) and HR(`E_n`). It contains Proposition 7.4.18, Theorem 7.2.15, the perturbation of generators and Lemma 7.4.12, part 4.

## The scope

* The theorem of Temkin in the field form enters as the named hypothesis `T3QuotedInputs.TemkinSplitDiscOver`, through Proposition 7.4.15. The older theorem takes `T3QuotedInputs.TemkinSplitDisc`, which is false as stated. The theorem of Knaf and Kuhlmann enters as `T3QuotedInputs.KnafKuhlmannTrivialBase`, through Proposition 7.4.18. The perturbation of generators, Theorem 3.52.6, enters as `T3QuotedInputs.PerturbationOfGenerators`. They are quoted from [Tem13, Theorem 3.2.6], [KK05, Theorem 3.4] and Section 3.52.
* The Setting enters as hypotheses: `F` is an intermediate field of `Ω | k` that is finitely generated over `k`, the valuation is trivial on `k` with the residue field `k`, the valuation ring of `Ω` has the Krull dimension 1, and each value of `F` has a power in the value group of `K = k(x)`. The last condition holds when the rational rank of `Γ_F` is `m`.
* The case `d ≤ m` of Theorem 7.4.19 is not in this file. It uses Theorem 7.3.12 (`T3CaseDAtMostM.caseDAtMostM`), which is stated for an abstract valued field `F`, and not for a subfield of `Ω`.
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it, and it does not prove a part of a proof of it.

## References

* The handbook, Volume 9, Section 7.4: Theorem 7.4.19, Propositions 7.4.15 and 7.4.18, Lemma 7.4.12. Section 7.2: Corollary 7.2.13 and Theorem 7.2.15.
* The handbook, Volume 9, Section 6.9: Theorem 6.9.9, Propositions 6.9.5 and 6.9.8, Lemma 6.9.1. Section 6.8: Corollary 6.8.10 and Theorem 6.8.12.
* [Tem13] M. Temkin, Inseparable local uniformization, Theorem 3.2.6.
* [KK05] H. Knaf and F.-V. Kuhlmann, Abhyankar places admit local uniformization in any characteristic, Theorem 3.4.
-/

open IntermediateField
open scoped NNReal

namespace Singularity

namespace T3BaseChangeSplit

open T1DescentAssembly T3QuotedInputs T3SeparableTower T3FrobeniusLink T3ClosurePDegree
  T3CompletionDegree T3AxSenTate T3FiniteExtensionHR T3SplitDisc T3BaseChangeHR

universe u

section Fields

variable {Ω : Type*} [Field Ω]

/-- **`F` over `K`** (Volume 9, Proposition 7.4.15 of the handbook, which is Proposition 6.9.5, a transfer step). If `k ≤ K ≤ F` and `F` is finitely generated over `k`, then `F` is finitely generated over `K`. -/
theorem fg_toIntermediateField {k K : Subfield Ω} {F : IntermediateField k Ω} (hkK : k ≤ K)
    (hKF : K ≤ F.toSubfield) (hF : F.FG) :
    (F.toSubfield.toIntermediateField (fun c => hKF c.2) : IntermediateField K Ω).FG := by
  obtain ⟨S, hS⟩ := hF
  refine ⟨S, le_antisymm ?_ ?_⟩
  · rw [adjoin_le_iff]
    intro a ha
    show a ∈ F
    rw [← hS]
    exact subset_adjoin k _ ha
  · intro a ha
    change a ∈ F at ha
    rw [← hS] at ha
    have h : (adjoin k (S : Set Ω)).toSubfield ≤ (adjoin K (S : Set Ω)).toSubfield := by
      rw [adjoin_toSubfield, Subfield.closure_le]
      rintro _ (⟨c, rfl⟩ | hs)
      · exact (adjoin K (S : Set Ω)).algebraMap_mem ⟨_, hkK c.2⟩
      · exact subset_adjoin K _ hs
    exact h ha

/-- **The field `k(x, t)` lies in `K(t)`** for `K = k(x)` (Volume 9, Proposition 7.4.15 of the handbook, which is Proposition 6.9.5, a transfer step). -/
theorem adjoin_insert_subset (k : Subfield Ω) {m : ℕ} (x : Fin m → Ω) (t : Ω) :
    (adjoin k (insert t (Set.range x)) : Set Ω) ⊆ ((genField k x)⟮t⟯ : Set Ω) := by
  have h : (adjoin k (insert t (Set.range x))).toSubfield ≤ ((genField k x)⟮t⟯).toSubfield := by
    rw [adjoin_toSubfield, Subfield.closure_le]
    rintro _ (⟨c, rfl⟩ | rfl | ⟨i, rfl⟩)
    · exact ((genField k x)⟮t⟯).algebraMap_mem ⟨_, Subfield.subset_closure (Or.inl c.2)⟩
    · exact mem_adjoin_simple_self _ _
    · exact ((genField k x)⟮t⟯).algebraMap_mem
        ⟨_, Subfield.subset_closure (Or.inr ⟨i, rfl⟩)⟩
  exact h

/-- **A transcendental coordinate** (Volume 9, Proposition 7.4.15 of the handbook, which is Proposition 6.9.5, a transfer step). If `(x, t)` is algebraically independent over `k`, then `t` is transcendental over `K = k(x)`. -/
theorem transcendental_genField {k : Subfield Ω} {m : ℕ} {x : Fin m → Ω} {t : Ω}
    (h : AlgebraicIndependent k (pairFamily x t)) : Transcendental (genField k x) t := by
  have h1 : Transcendental (Algebra.adjoin k (Set.range x)) t :=
    (AlgebraicIndependent.option_iff.1 h).2
  have h2 : Transcendental (adjoin k (Set.range x)) t :=
    IntermediateField.transcendental_adjoin_iff.2 h1
  intro ha
  refine h2 (isAlgebraic_of_range_subset ?_ ha)
  rintro _ ⟨c, rfl⟩
  have hc : c.1 ∈ (adjoin k (Set.range x)).toSubfield := by
    rw [adjoin_toSubfield_eq_genField]
    exact c.2
  exact ⟨⟨c.1, hc⟩, rfl⟩

/-- **The theorem of the primitive element** for a field `L₀(B)` with `B` finite and separable over `L₀` (Volume 9, Proposition 7.4.18, Step 1, of the handbook, which is Proposition 6.9.8, Step 1). -/
theorem exists_primitive {L₀ : Subfield Ω} (B : Finset Ω) (hB : ∀ b ∈ B, IsSeparable L₀ b) :
    ∃ b : Ω, IsSeparable L₀ b ∧
      (Subfield.closure ((L₀ : Set Ω) ∪ B) : Set Ω) = (L₀⟮b⟯ : Set Ω) := by
  set E := adjoin L₀ (B : Set Ω)
  have : FiniteDimensional L₀ E := finiteDimensional_adjoin fun b hb => (hB b hb).isIntegral
  have : Algebra.IsSeparable L₀ E := (isSeparable_adjoin_iff_isSeparable L₀ Ω).2 hB
  obtain ⟨α, hα⟩ := Field.exists_primitive_element L₀ E
  refine ⟨α, ?_, ?_⟩
  · have h := Algebra.IsSeparable.isSeparable L₀ α
    unfold IsSeparable at h ⊢
    rwa [IntermediateField.minpoly_eq] at h
  · have h1 : E = L₀⟮(α : Ω)⟯ := by rw [← lift_adjoin_simple, hα, lift_top]
    rw [← h1]
    show _ = ((adjoin L₀ (B : Set Ω)).toSubfield : Set Ω)
    rw [adjoin_toSubfield]
    congr 3
    ext z
    exact ⟨fun hz => ⟨⟨z, hz⟩, rfl⟩, by rintro ⟨c, rfl⟩; exact c.2⟩

end Fields

section Values

variable {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0] [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial]

omit [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial] in
/-- **A finite distance** (Volume 9, Proposition 7.4.15 of the handbook, which is Proposition 6.9.5). If `T` is not a limit of elements of `A`, then there is `ρ > 0` with `ρ ≤ ν(T - c)` for each `c ∈ A`. -/
theorem exists_distance {A : Set Ω} {T : Ω}
    (h : ¬ IsLimit (Valued.v : Valuation Ω ℝ≥0).valuationSubring A T) :
    ∃ ρ : ℝ≥0, 0 < ρ ∧ ∀ c ∈ A, ρ ≤ Valued.v (T - c) := by
  have he := Valuation.isEquiv_valuation_valuationSubring (Valued.v : Valuation Ω ℝ≥0)
  unfold IsLimit at h
  push Not at h
  obtain ⟨z, hz, h⟩ := h
  exact ⟨Valued.v z, pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hz),
    fun c hc => he.le_iff_le.2 (h c hc)⟩

/-- **Values of the closure** (Volume 9, Proposition 7.4.15 of the handbook, which is Proposition 6.9.5, the hypothesis on the values). If each value of `F` has a power in the values of `K`, then so has each value of the closure of `F`. -/
theorem exists_pow_valuation_eq_of_mem_closure {F K : Set Ω}
    (htor : ∀ a ∈ F, a ≠ 0 → ∃ N : ℕ, 0 < N ∧ ∃ b ∈ K,
      (Valued.v : Valuation Ω ℝ≥0).valuationSubring.valuation (a ^ N) =
        (Valued.v : Valuation Ω ℝ≥0).valuationSubring.valuation b)
    {a : Ω} (ha : a ∈ closure F) (ha0 : a ≠ 0) :
    ∃ N : ℕ, 0 < N ∧ ∃ b ∈ K, (Valued.v : Valuation Ω ℝ≥0).valuationSubring.valuation (a ^ N) =
      (Valued.v : Valuation Ω ℝ≥0).valuationSubring.valuation b := by
  obtain ⟨f, hf, hlt⟩ := isLimit_iff_mem_closure.2 ha a ha0
  obtain ⟨N, hN, b, hb, he⟩ := htor f hf (ne_zero_of_lt _ ha0 hlt)
  refine ⟨N, hN, b, hb, ?_⟩
  rw [map_pow, ← eq_of_lt _ hlt, ← map_pow, he]

end Values

section Main

variable {Ω : Type u} [Field Ω] [Valued Ω ℝ≥0] [IsAlgClosed Ω] [CompleteSpace Ω]
  [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial] {p : ℕ} [hp : Fact p.Prime] [CharP Ω p]
  {k : Subfield Ω} [IsAlgClosed k] {m : ℕ}

omit [IsAlgClosed Ω] [CompleteSpace Ω] in
/-- **The field `\hat K_n`** (Volume 9, Section 7.4 of the handbook, before Lemma 7.4.12, which is Lemma 6.9.1). For `u_i ^ p ^ n = x_i`, the field of the `a` with `a ^ p ^ n ∈ \hat K` is the closure of `K_n = k(u)`. -/
theorem coe_hatK {x u : Fin m → Ω} {n : ℕ} (hu : ∀ i, u i ^ p ^ n = x i) :
    (hatK (genField k x).topologicalClosure p n : Set Ω) =
      closure (adjoin k (Set.range u) : Set Ω) := by
  have hU : ∀ z ∈ adjoin k (Set.range u), z ^ p ^ n ∈ genField k x := by
    have h : (adjoin k (Set.range u)).toSubfield ≤
        (genField k x).comap (iterateFrobenius Ω p n) := by
      rw [adjoin_toSubfield, Subfield.closure_le]
      rintro _ (⟨c, rfl⟩ | ⟨i, rfl⟩)
      · rw [SetLike.mem_coe, Subfield.mem_comap, iterateFrobenius_def]
        have hc : (c : Ω) ∈ genField k x := Subfield.subset_closure (Or.inl c.2)
        exact pow_mem hc _
      · rw [SetLike.mem_coe, Subfield.mem_comap, iterateFrobenius_def, hu]
        exact Subfield.subset_closure (Or.inr ⟨i, rfl⟩)
    intro z hz
    have := h hz
    rwa [Subfield.mem_comap, iterateFrobenius_def] at this
  have hX : ∀ a ∈ genField k x, ∃ z ∈ adjoin k (Set.range u), z ^ p ^ n = a := by
    have h : genField k x ≤ (adjoin k (Set.range u)).toSubfield.map (iterateFrobenius Ω p n) := by
      rw [genField, Subfield.closure_le]
      rintro a (hc | ⟨i, rfl⟩)
      · obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (⟨a, hc⟩ : k) (pow_pos hp.out.pos n)
        refine Subfield.mem_map.2 ⟨d, (adjoin k (Set.range u)).algebraMap_mem d, ?_⟩
        rw [iterateFrobenius_def]
        exact congrArg Subtype.val hd
      · refine Subfield.mem_map.2 ⟨u i, subset_adjoin k _ ⟨i, rfl⟩, ?_⟩
        rw [iterateFrobenius_def, hu]
    intro a ha
    obtain ⟨z, hz, rfl⟩ := Subfield.mem_map.1 (h ha)
    exact ⟨z, hz, by rw [iterateFrobenius_def]⟩
  have hpre : (hatK (genField k x).topologicalClosure p n : Set Ω) =
      (fun a : Ω => a ^ p ^ n) ⁻¹' ((genField k x).topologicalClosure : Set Ω) := by
    ext a
    rw [SetLike.mem_coe, mem_hatK]
    rfl
  apply le_antisymm
  · intro a ha
    rw [SetLike.mem_coe, mem_hatK] at ha
    rw [T3PDegreeAtMostM.mem_closure_iff_valuation]
    intro ε hε
    obtain ⟨c, hc, hlt⟩ :=
      T3PDegreeAtMostM.mem_closure_iff_valuation.1 ha (ε ^ p ^ n) (pow_pos hε _)
    obtain ⟨z, hz, rfl⟩ := hX c hc
    refine ⟨z, hz, ?_⟩
    rw [← sub_pow_char_pow, map_pow] at hlt
    exact lt_of_pow_lt_pow_left₀ _ (by positivity) hlt
  · have hcl : IsClosed (hatK (genField k x).topologicalClosure p n : Set Ω) := by
      rw [hpre]
      exact (Subfield.isClosed_topologicalClosure _).preimage (continuous_pow _)
    refine closure_minimal (fun z hz => ?_) hcl
    rw [SetLike.mem_coe, mem_hatK]
    exact Subfield.le_topologicalClosure _ (hU z hz)

/-- **`F ⊄ C_x`** (Volume 9, the proof of Theorem 7.4.19 of the handbook, which is Theorem 6.9.9, with Corollary 7.2.13, which is Corollary 6.8.10). If `d = m + 1`, then some element of `F` is not a limit of elements that are algebraic over `K = k(x)`. -/
theorem exists_not_isLimit {F : IntermediateField k Ω} {x : Fin m → Ω} (hxF : ∀ i, x i ∈ F)
    (hFv : ∃ a ∈ F, Valued.v a ≠ 0 ∧ Valued.v a ≠ 1)
    (hd : pDegree F.toSubfield.topologicalClosure p = p ^ (m + 1)) :
    ∃ a ∈ F, ¬ IsLimit (Valued.v : Valuation Ω ℝ≥0).valuationSubring
      {z | IsAlgebraic (genField k x) z} a := by
  by_contra! h
  have hFC : (F.toSubfield : Set Ω) ⊆ closure (algClosure (genField k x) : Set Ω) := by
    intro a ha
    have h1 := isLimit_iff_mem_closure.1 (h a ha)
    convert h1 using 2
    ext z
    exact mem_algebraicClosure_iff
  have hle := (finiteDimensional_and_pDegree_closure_le_of_subset (p := p) exists_pow_eq x
    (fun c hc => F.algebraMap_mem ⟨c, hc⟩) hxF hFv hFC).2
  rw [hd] at hle
  exact absurd hle (not_le.2 (Nat.pow_lt_pow_right hp.out.one_lt (Nat.lt_succ_self m)))

include hp in
/-- **Theorem 7.4.19, the case `d = m + 1`, over `k`, from the form in rank one of the theorem of Knaf and Kuhlmann** (Volume 9 of the handbook, which is Theorem 6.9.9). This is `hrWith_fieldFn_of_temkinOver` with `KnafKuhlmannTrivialBaseRankOne` in place of `KnafKuhlmannTrivialBase`. The valuation has values in `ℝ≥0`, so the form in rank one is sufficient. -/
theorem hrWith_fieldFn_of_temkinOver_rankOne (hT : TemkinSplitDiscOver.{u} p)
    (hKK : KnafKuhlmannTrivialBaseRankOne.{u}) (hP : PerturbationOfGenerators.{u})
    (hW : ringKrullDim (Valued.v : Valuation Ω ℝ≥0).valuationSubring = 1) (hm : 0 < m)
    (hk : ∀ c : k, c ≠ 0 →
      (Valued.v : Valuation Ω ℝ≥0).valuationSubring.valuation (algebraMap k Ω c) = 1)
    (hres : ∀ a ∈ (Valued.v : Valuation Ω ℝ≥0).valuationSubring, ∃ c : k,
      (Valued.v : Valuation Ω ℝ≥0).valuationSubring.valuation (a - algebraMap k Ω c) < 1)
    {F : IntermediateField k Ω} (hFfg : F.FG) {x : Fin m → Ω} (hxF : ∀ i, x i ∈ F)
    (hx0 : ∀ i, x i ≠ 0) (hx : HasFreeValues (Valued.v : Valuation Ω ℝ≥0).valuationSubring x)
    {t : Ω} (htF : t ∈ F) (hind : AlgebraicIndependent k (pairFamily x t))
    (hsep : ∀ z ∈ F, IsSeparable (adjoin k (insert t (Set.range x))) z)
    (htor : ∀ a ∈ F, a ≠ 0 → ∃ N : ℕ, 0 < N ∧ ∃ b ∈ genField k x,
      (Valued.v : Valuation Ω ℝ≥0).valuationSubring.valuation (a ^ N) =
        (Valued.v : Valuation Ω ℝ≥0).valuationSubring.valuation b)
    (hd : pDegree F.toSubfield.topologicalClosure p = p ^ (m + 1)) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ u : Fin m → Ω, (∀ i, u i ^ p ^ n = x i) →
      ∃ (y : Fin m → Ω) (T' : Ω),
        HRWith k (Valued.v : Valuation Ω ℝ≥0).valuationSubring (fieldFn k F u).toSubfield y T' ∧
        HRWith k (Valued.v : Valuation Ω ℝ≥0).valuationSubring (fieldEn p F x n)
          (fun i => y i ^ p ^ n) (T' ^ p ^ n) := by
  set W := (Valued.v : Valuation Ω ℝ≥0).valuationSubring
  set K := genField k x with hKdef
  have hKF : K ≤ F.toSubfield := by
    rw [hKdef, genField, Subfield.closure_le]
    rintro _ (hc | ⟨i, rfl⟩)
    · exact F.algebraMap_mem ⟨_, hc⟩
    · exact hxF i
  have hkK : k ≤ K := fun c hc => Subfield.subset_closure (Or.inl hc)
  set FK : IntermediateField K Ω := F.toSubfield.toIntermediateField (fun c => hKF c.2)
  set Kc := K.topologicalClosure
  set Fc := F.toSubfield.topologicalClosure
  have hFv := exists_valuation_ne_of_hasFreeValues hm hxF hx0 hx
  have hsepK : ∀ a ∈ FK, IsSeparable K⟮t⟯ a := fun a ha =>
    isSeparable_of_range_subset (by
      rintro _ ⟨c, rfl⟩
      exact ⟨⟨c.1, adjoin_insert_subset k x t c.2⟩, rfl⟩) (hsep a ha)
  have htorc : ∀ a ∈ Fc, a ≠ 0 → ∃ N : ℕ, 0 < N ∧ ∃ b ∈ Kc, W.valuation (a ^ N) = W.valuation b :=
    fun a ha ha0 =>
      let ⟨N, hN, b, hb, he⟩ := exists_pow_valuation_eq_of_mem_closure htor ha ha0
      ⟨N, hN, b, Subfield.le_topologicalClosure _ hb, he⟩
  have hKKc : K ≤ Kc := Subfield.le_topologicalClosure K
  have hKcFc : Kc ≤ Fc := Subfield.topologicalClosure_minimal K
    (hKF.trans (Subfield.le_topologicalClosure _)) (Subfield.isClosed_topologicalClosure _)
  have hFFc : ∀ a ∈ FK, a ∈ Fc := fun a ha => Subfield.le_topologicalClosure _ ha
  have hKd : ∀ y ∈ Kc, IsLimit W (K : Set Ω) y := fun y hy => isLimit_iff_mem_closure.2 hy
  have hFd : ∀ y ∈ Fc, IsLimit W (FK : Set Ω) y := fun y hy => isLimit_iff_mem_closure.2 hy
  have hKcl : IsClosedField W Kc := isClosedField_iff.2 (Subfield.isClosed_topologicalClosure _)
  have hFcl : IsClosedField W Fc := isClosedField_iff.2 (Subfield.isClosed_topologicalClosure _)
  have hFKfg : FK.FG := fg_toIntermediateField hkK hKF hFfg
  have htK : Transcendental K t := transcendental_genField hind
  have hFC : ∃ a ∈ FK, ¬ IsLimit W {z | IsAlgebraic K z} a := by
    obtain ⟨a, ha, h⟩ := exists_not_isLimit (k := k) (p := p) hxF hFv hd
    exact ⟨a, ha, h⟩
  have hc : IsSeqComplete W := isSeqComplete
  obtain ⟨n₀, hn₀⟩ := exists_splitDisc_over (k := k) (Ω := Ω) hT hp.out W hW hc hk hres
    (fun c => hkK c.2) hKKc hKcFc hFFc hKd hFd hKcl hFcl hFKfg htF htK hsepK htorc hFC
  refine ⟨n₀, fun n hn u hu => ?_⟩
  obtain ⟨B, T, hB, hlle, hTm, hlim, -, hnl⟩ := hn₀ n hn
  set L₀ := hatK Kc p n
  set l := Subfield.closure ((L₀ : Set Ω) ∪ B)
  have hL₀ : (L₀ : Set Ω) = closure (adjoin k (Set.range u) : Set Ω) := coe_hatK hu
  obtain ⟨b, hb, hl⟩ := exists_primitive B fun b hb' => (hB b hb').2
  obtain ⟨ρ, hρ0, hρ⟩ := exists_distance hnl
  set Fn := fieldFn k F u
  have hhatF : (hatF Fc Kc p n : Set Ω) ⊆ closure (Fn : Set Ω) := by
    have h : hatF Fc Kc p n ≤ Fn.toSubfield.topologicalClosure := by
      rw [hatF, Subfield.closure_le]
      rintro a (ha | ha)
      · exact closure_mono (subset_fieldFn F u) ha
      · rw [hL₀] at ha
        exact closure_mono (adjoin.mono k _ _ Set.subset_union_right) ha
    exact h
  have hlT1 : (l⟮T⟯ : Set Ω) ⊆ hatF Fc Kc p n := by
    have h : l⟮T⟯ ≤ (hatF Fc Kc p n).toIntermediateField (fun c => hlle c.2) :=
      adjoin_simple_le_iff.2 hTm
    exact h
  have hFnF : (Fn : Set Ω) ⊆ hatF Fc Kc p n := by
    have h : Fn.toSubfield ≤ hatF Fc Kc p n := by
      rw [show Fn = adjoin k ((F : Set Ω) ∪ Set.range u) from rfl, adjoin_toSubfield,
        Subfield.closure_le]
      rintro _ (⟨c, rfl⟩ | ha | ⟨i, rfl⟩)
      · exact Subfield.subset_closure
          (Or.inl (Subfield.le_topologicalClosure _ (F.algebraMap_mem c)))
      · exact Subfield.subset_closure (Or.inl (Subfield.le_topologicalClosure _ ha))
      · refine Subfield.subset_closure (Or.inr ?_)
        rw [SetLike.mem_coe, mem_hatK, hu]
        exact Subfield.le_topologicalClosure _ (Subfield.subset_closure (Or.inr ⟨i, rfl⟩))
    exact h
  have hlT2 : (Subfield.closure (insert T ((L₀ : Set Ω) ∪ B)) : Set Ω) ⊆ (l⟮T⟯ : Set Ω) := by
    have h : Subfield.closure (insert T ((L₀ : Set Ω) ∪ B)) ≤ (l⟮T⟯).toSubfield := by
      rw [Subfield.closure_le]
      rintro a (rfl | ha)
      · exact mem_adjoin_simple_self l a
      · exact (l⟮T⟯).algebraMap_mem ⟨a, Subfield.subset_closure ha⟩
    exact h
  have hlT : closure (l⟮T⟯ : Set Ω) = closure (Fn : Set Ω) := by
    apply le_antisymm
    · exact closure_minimal (hlT1.trans hhatF) isClosed_closure
    · refine closure_minimal (fun z hz => ?_) isClosed_closure
      exact closure_mono hlT2 (isLimit_iff_mem_closure.1 (hlim z (hFnF hz)))
  obtain ⟨y, T', -, h1, h2⟩ := hrWith_fieldFn_of_coordinate_rankOne hKK hP hW hm hk hres hFfg hxF
    hx0 hx htF hind hsep hd n hu hL₀ hb hl hρ0 (fun c hc => hρ c hc) hlT (B := Fn)
    (fun z hz => subset_fieldFn F u hz) le_rfl (hhatF hTm)
  exact ⟨y, T', h1, h2⟩

include hp in
/-- **Theorem 7.4.19, the case `d = m + 1`, over `k`** (Volume 9 of the handbook, which is Theorem 6.9.9). Assume the corrected theorem of Temkin in the field form (`TemkinSplitDiscOver`), the theorem of Knaf and Kuhlmann and the perturbation of generators. Let `F` be finitely generated over `k` with `d = m + 1`, let `x ∈ F^m` be nonzero with values that are linearly independent over `ℚ`, let `F` be separable over `k(x, t)`, and let each value of `F` have a power in the values of `K = k(x)`. Then there is `n₀` such that for each `n ≥ n₀` and each `u` with `u_i ^ p ^ n = x_i` there are `y ∈ F_n^m` and `T' ∈ F_n` such that HR(`F_n`) holds with `(y, T')` and HR(`E_n`) holds with `(y ^ p ^ n, T' ^ p ^ n)`. -/
theorem hrWith_fieldFn_of_temkinOver (hT : TemkinSplitDiscOver.{u} p)
    (hKK : KnafKuhlmannTrivialBase.{u})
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
    (htor : ∀ a ∈ F, a ≠ 0 → ∃ N : ℕ, 0 < N ∧ ∃ b ∈ genField k x,
      (Valued.v : Valuation Ω ℝ≥0).valuationSubring.valuation (a ^ N) =
        (Valued.v : Valuation Ω ℝ≥0).valuationSubring.valuation b)
    (hd : pDegree F.toSubfield.topologicalClosure p = p ^ (m + 1)) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ u : Fin m → Ω, (∀ i, u i ^ p ^ n = x i) →
      ∃ (y : Fin m → Ω) (T' : Ω),
        HRWith k (Valued.v : Valuation Ω ℝ≥0).valuationSubring (fieldFn k F u).toSubfield y T' ∧
        HRWith k (Valued.v : Valuation Ω ℝ≥0).valuationSubring (fieldEn p F x n)
          (fun i => y i ^ p ^ n) (T' ^ p ^ n) :=
  hrWith_fieldFn_of_temkinOver_rankOne hT hKK.rankOne hP hW hm hk hres hFfg hxF hx0 hx htF hind
    hsep htor hd

include hp in
/-- **Theorem 7.4.19, the case `d = m + 1`** (Volume 9 of the handbook, which is Theorem 6.9.9). Assume the theorem of Temkin in the field form (`TemkinSplitDisc`, which is false as stated; see `hrWith_fieldFn_of_temkinOver` for the corrected form), the theorem of Knaf and Kuhlmann and the perturbation of generators. Let `F` be finitely generated over `k` with `d = m + 1`, let `x ∈ F^m` be nonzero with values that are linearly independent over `ℚ`, let `F` be separable over `k(x, t)`, and let each value of `F` have a power in the values of `K = k(x)`. Then there is `n₀` such that for each `n ≥ n₀` and each `u` with `u_i ^ p ^ n = x_i` there are `y ∈ F_n^m` and `T' ∈ F_n` such that HR(`F_n`) holds with `(y, T')` and HR(`E_n`) holds with `(y ^ p ^ n, T' ^ p ^ n)`. -/
theorem hrWith_fieldFn_of_temkin (hT : TemkinSplitDisc.{u} p) (hKK : KnafKuhlmannTrivialBase.{u})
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
    (htor : ∀ a ∈ F, a ≠ 0 → ∃ N : ℕ, 0 < N ∧ ∃ b ∈ genField k x,
      (Valued.v : Valuation Ω ℝ≥0).valuationSubring.valuation (a ^ N) =
        (Valued.v : Valuation Ω ℝ≥0).valuationSubring.valuation b)
    (hd : pDegree F.toSubfield.topologicalClosure p = p ^ (m + 1)) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ u : Fin m → Ω, (∀ i, u i ^ p ^ n = x i) →
      ∃ (y : Fin m → Ω) (T' : Ω),
        HRWith k (Valued.v : Valuation Ω ℝ≥0).valuationSubring (fieldFn k F u).toSubfield y T' ∧
        HRWith k (Valued.v : Valuation Ω ℝ≥0).valuationSubring (fieldEn p F x n)
          (fun i => y i ^ p ^ n) (T' ^ p ^ n) :=
  hrWith_fieldFn_of_temkinOver (temkinSplitDiscOver_of_temkinSplitDisc hT) hKK hP hW hm hk hres
    hFfg hxF hx0 hx htF hind hsep htor hd

end Main

end T3BaseChangeSplit

end Singularity
