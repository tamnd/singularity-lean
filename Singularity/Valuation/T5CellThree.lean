/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5Termination
import Singularity.Valuation.T5ExchangeTransType
import Singularity.Valuation.T9Henselization
import Singularity.Valuation.T4TaylorBound
import Singularity.Valuation.T4Final

/-!
# Cell 3 of the case of algebraic type with no hypothesis

This file is a step to Target T5 of the milestone S13 (issue #678), box A3 of the plan. It proves three results on the case of algebraic type of Part T5-R (`Singularity.PropertyMSecondLevelAlgebraic`), from the research note A3 of Target T5.

The values are in multiplicative notation: a larger additive value is a smaller multiplicative value.

1. **Lemma L1** (`isExchangePair_of_isGeneratingGoodPair`). A good pair `(u, v)` of `F` that generates `F` (`Singularity.T5Termination.IsGeneratingGoodPair`) gives the exchange pair `(u, ι v)` of `Singularity.T5Assembly.IsExchangePair`. The element `ι v` is in `ι F`, so the last condition of an exchange pair is empty, and `k(x, u)(ι v)` is `ι F`. With Theorem 9.4.6 and Corollaries 9.4.21 and 9.4.22 (`Singularity.T5SettingS.hasPropertyM_of_isExchangePair_holds`), this gives M(`F`) on cell 3 with no hypothesis (Volume 9, Corollary 3.59.11 and Theorem 9.5.10, of the handbook).
2. **Proposition A3.1** (`hasTranscendentalApproximationType_of_not_hasFiniteDistance`). In the data of Part T5-R, if the distance `λ₁` of `t₁` from `K₀ = k(x)` is infinite, then the approximation type of `t₂` over `k(x, t₁)` is transcendental. So cell 1 has no data of algebraic type. The proof: `t₂` has no best approximation in `K₀`, because `F/K₀` is immediate. The henselization of `K₀` in `Ω` is algebraically maximal (fact (M1) of Section 3.55). So `t₂` is a limit of a pseudo Cauchy sequence in `K₀` of transcendental type (Proposition 9.5.57, part 2). The field `K₀` is dense in `k(x, t₁)`, because `t₁` is dense over `K₀`, so the sequence is of transcendental type over `k(x, t₁)` (Volume 9, Lemma 3.58.5, in the form of `Singularity.T9Henselization`), and Lemma 3.58.4, part 1, gives the transcendental type.
3. **The weak second level exchange** (`WeakSecondLevelExchange`). In the data of Part T5-R with `λ₁ < ∞` and `t₂` of algebraic type, the closure form (C) of Target T4 holds, or there is a datum of Theorem 9.4.6 (`IsDescentDatum`). The statement SLE gives it (`weakSecondLevelExchange_of_secondLevelExchange`), and it gives `Singularity.PropertyMSecondLevelAlgebraic p` (`propertyMSecondLevelAlgebraic_of_weakSecondLevelExchange`).

## Main results

* `Singularity.T5CellThree.isExchangePair_of_isGeneratingGoodPair`: Lemma L1.
* `Singularity.T5CellThree.propertyMSecondLevelAlgebraicCellThree_holds`: cell 3 of the case of algebraic type, with no hypothesis.
* `Singularity.T5CellThree.hasTranscendentalApproximationType_of_not_hasFiniteDistance`: Proposition A3.1.
* `Singularity.T5CellThree.hasFiniteDistance_of_isAlgebraicApproximationType`: cell 1 has no data of algebraic type.
* `Singularity.T5CellThree.propertyMSecondLevelAlgebraic_iff_cellFour`: the case of algebraic type holds if and only if it holds on cell 4.
* `Singularity.T5CellThree.closure_or_isDescentDatum_of_isExchangePair`: an exchange pair gives (C) or a datum of Theorem 9.4.6 (Volume 9, Proposition 9.46.1, part 2, of the handbook).
* `Singularity.T5CellThree.weakSecondLevelExchange_of_secondLevelExchange` and `Singularity.T5CellThree.propertyMSecondLevelAlgebraic_of_weakSecondLevelExchange`: SLE gives WSLE, and WSLE gives the case of algebraic type.

## What is not proved

* Cell 4 (`PropertyMSecondLevelAlgebraicCellFour`, Volume 9, Theorem 9.5.10 and Question 3.59.15 of the handbook) is open. So the case of algebraic type (box A3) is open.
* The statement WSLE is open. The statement SLE is false at `τ = 1` (handbook Theorem 9.71.8), so `weakSecondLevelExchange_of_secondLevelExchange` is vacuous.

## References

* The handbook, Volume 9, Section 9.1 (the table of the cells), Corollary 3.59.11, Lemmas 3.58.4 and 3.58.5, Theorem 9.4.6, Corollaries 9.4.21 and 9.4.22, Proposition 9.5.57 and Theorem 9.5.10.
* The research note A3 of Target T5: Lemma L1 and Proposition A3.1.
-/

universe u

open IntermediateField Polynomial

namespace Singularity

namespace T5CellThree

open T5Bridge T5Assembly T5Termination T1DescentAssembly

/-! ### Lemma L1 -/

section Map

variable {k F Ω : Type*} [Field k] [Field F] [Algebra k F] [Field Ω] [Algebra k Ω] [Algebra F Ω]
  [IsScalarTower k F Ω] {V : ValuationSubring F} {W : ValuationSubring Ω}

/-- **The transcendence in `Ω`.** If `a` is transcendental over `E`, then `ι a` is transcendental over `ι E`. -/
theorem transcendental_map {E : IntermediateField k F} {a : F} (h : Transcendental E a) :
    Transcendental (E.map (IsScalarTower.toAlgHom k F Ω)) (algebraMap F Ω a) :=
  h.ringHom_of_comp_eq (E.equivMap (IsScalarTower.toAlgHom k F Ω)) (algebraMap F Ω)
    (E.equivMap _).surjective (algebraMap F Ω).injective (RingHom.ext fun _ => rfl)

/-- **An immediate extension in `Ω`.** Let `W ∩ F = V`. If `L/K` is immediate, then `ι L / ι K` is immediate. -/
theorem isImmediateOver_map (hW : W.comap (algebraMap F Ω) = V) {K L : IntermediateField k F}
    (h : IsImmediateOver V K L) :
    IsImmediateOver W (K.map (IsScalarTower.toAlgHom k F Ω))
      (L.map (IsScalarTower.toAlgHom k F Ω)) := by
  refine ⟨fun z hz => ?_, fun z hz hz1 => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := (mem_map _).1 hz
    obtain ⟨c, hc, hac⟩ := h.1 a ha
    exact ⟨algebraMap F Ω c, (mem_map _).2 ⟨c, hc, rfl⟩,
      (valuation_eq_iff_of_comap_eq hW a c).1 hac⟩
  · obtain ⟨a, ha, rfl⟩ := (mem_map _).1 hz
    have ha1 : V.valuation a = 1 := (valuation_eq_one_iff_of_comap_eq hW a).2 hz1
    obtain ⟨c, hc, hac⟩ := h.2 a ha ha1
    refine ⟨algebraMap F Ω c, (mem_map _).2 ⟨c, hc, rfl⟩, ?_⟩
    have h' := (valuation_lt_iff_of_comap_eq hW (a - c) 1).1 (by rwa [map_one])
    rw [map_one, map_one, map_sub] at h'
    exact h'

variable [IsAlgClosed Ω] [Algebra.IsAlgebraic F Ω] {m : ℕ} {x : Fin m → F}

/-- **Lemma L1** (the glue lemma of cell 3, Volume 9, Corollary 3.59.11 of the handbook). Let `W ∩ F = V`, and let `(u, v)` be a good pair that generates `F`. Then `(u, ι v)` is an exchange pair. The element `ι v` is in `ι F`, so the last condition is empty, and `k(x, u)(ι v) = ι F` is in its henselization. -/
theorem isExchangePair_of_isGeneratingGoodPair (hW : W.comap (algebraMap F Ω) = V) {u v : F}
    (h : IsGeneratingGoodPair k V x u v) : IsExchangePair k W x u (algebraMap F Ω v) := by
  obtain ⟨htr, hg, htop⟩ := h
  have hsup : baseIn k Ω x u ⊔ adjoin k {algebraMap F Ω v} =
      (IsScalarTower.toAlgHom k F Ω).fieldRange := by
    rw [show algebraMap F Ω v = IsScalarTower.toAlgHom k F Ω v from rfl, baseIn_sup_eq_map x u v,
      htop, AlgHom.fieldRange_eq_map]
  refine ⟨algebraMap_mem_henselization v, transcendental_map htr, ?_,
    Or.inl (isGoodOver_map hW hg), fun hv => absurd (AlgHom.mem_fieldRange.2 ⟨v, rfl⟩) hv⟩
  rw [hsup]
  exact (isHenselizationIn_henselization W.valuation _).le

end Map

/-! ### Proposition A3.1 -/

section Dense

variable {E L : Type*} [Field E] [Field L] [Algebra E L] {W : ValuationSubring L} {c : ℕ → E}
  {t : L} (H : IntermediateField E L)

/-- **The value at the elements `c n` is eventually the value at `t`, over a dense extension.** The form of `Singularity.T9Henselization.exists_valuation_aeval_eq_of_dense` for an extension `H` of `E` that is not algebraic, with `t` transcendental over `H`. -/
theorem exists_valuation_aeval_eq_of_transcendental (h : IsTranscendentalPseudoLimit W c t)
    (ht : Transcendental H t) (hd : ∀ z ∈ H, IsValuationLimit E W z) {g : H[X]} (hg : g ≠ 0) :
    ∃ N, ∀ n, N ≤ n →
      W.valuation (aeval (algebraMap E L (c n)) g) = W.valuation (aeval t g) := by
  classical
  have hgt : aeval t g ≠ 0 := fun h0 => ht ⟨g, hg, h0⟩
  have hδ : W.valuation (aeval t g) ≠ 0 := by rwa [Ne, Valuation.zero_iff]
  obtain ⟨b, hb0, htb, hcb⟩ := T9Henselization.exists_bound h
  have hbj : ∀ j : ℕ, aeval t g / b ^ j ≠ 0 := fun j => div_ne_zero hgt (pow_ne_zero j hb0)
  choose e he using fun j => hd (g.coeff j : L) (g.coeff j).2 (aeval t g / b ^ j) (hbj j)
  have he' : ∀ j ∈ Finset.range (g.natDegree + 1),
      W.valuation ((g.coeff j : L) - algebraMap E L (e j)) * W.valuation b ^ j <
        W.valuation (aeval t g) := fun j _ => by
    have hpos : 0 < W.valuation b ^ j :=
      zero_lt_iff.mpr (pow_ne_zero j ((Valuation.ne_zero_iff _).mpr hb0))
    calc W.valuation ((g.coeff j : L) - algebraMap E L (e j)) * W.valuation b ^ j
        < W.valuation (aeval t g / b ^ j) * W.valuation b ^ j := mul_lt_mul_of_pos_right (he j) hpos
      _ = W.valuation (aeval t g) := by
        rw [map_div₀, map_pow, div_mul_cancel₀ _ hpos.ne']
  set g' : E[X] := ∑ j ∈ Finset.range (g.natDegree + 1), C (e j) * X ^ j
  have hclose : ∀ x : L, W.valuation x ≤ W.valuation b →
      W.valuation (aeval x g - aeval x g') < W.valuation (aeval t g) := fun x hx =>
    T9Henselization.valuation_aeval_sub_lt H g e hδ he' hx
  have hg't : W.valuation (aeval t g') = W.valuation (aeval t g) := by
    rw [show aeval t g' = aeval t g - (aeval t g - aeval t g') by ring]
    exact Valuation.map_sub_eq_of_lt_left _ (hclose t htb)
  obtain ⟨N, hN⟩ := T9Kaplansky.exists_valuation_eval_eq_aeval h g'
  refine ⟨N, fun n hn => ?_⟩
  set x := algebraMap E L (c n)
  have hx : W.valuation (aeval x g') = W.valuation (aeval t g) := by
    rw [aeval_algebraMap_apply_eq_algebraMap_eval, hN n hn, hg't]
  rw [show aeval x g = aeval x g' + (aeval x g - aeval x g') by ring,
    Valuation.map_add_eq_of_lt_left _ (by rw [hx]; exact hclose x (hcb n)), hx]

/-- **Transcendental type over a dense extension.** Let `t` be a limit of a pseudo Cauchy sequence `c` in `E` of transcendental type, let `E` be dense in `H`, and let `t` be transcendental over `H`. Then the sequence `c` in `H` is of transcendental type, with the limit `t`. -/
theorem isTranscendentalPseudoLimit_of_transcendental (h : IsTranscendentalPseudoLimit W c t)
    (ht : Transcendental H t) (hd : ∀ z ∈ H, IsValuationLimit E W z) :
    IsTranscendentalPseudoLimit W (fun n => algebraMap E H (c n)) t := by
  have hmap : ∀ x : E, algebraMap H L (algebraMap E H x) = algebraMap E L x := fun x =>
    (IsScalarTower.algebraMap_apply E H L x).symm
  refine ⟨?_, ?_, fun g => ?_⟩
  · simpa only [hmap] using h.pseudoCauchy
  · simpa only [hmap] using h.pseudoLimit
  · rcases eq_or_ne g 0 with rfl | hg
    · exact ⟨0, fun n _ => by simp⟩
    obtain ⟨N, hN⟩ := exists_valuation_aeval_eq_of_transcendental H h ht hd hg
    refine ⟨N, fun n hn => ?_⟩
    rw [← aeval_algebraMap_apply_eq_algebraMap_eval, ← aeval_algebraMap_apply_eq_algebraMap_eval,
      hmap, hmap, hN n hn, hN N le_rfl]

end Dense

section CellOne

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {V : ValuationSubring F} {m : ℕ}
  {x : Fin m → F} {t₁ t₂ : F}

/-- **Proposition A3.1** (cell 1 has no data of algebraic type). Let `k` be algebraically closed of characteristic `p > 0`, let `V` have dimension 1 and contain `k`, and assume the data of Part T5-R. If the distance `λ₁` of `t₁` from `K₀ = k(x)` is infinite, then the approximation type of `t₂` over `k(x, t₁)` is transcendental. -/
theorem hasTranscendentalApproximationType_of_not_hasFiniteDistance (p : ℕ) [Fact p.Prime]
    [IsAlgClosed k] [CharP k p] (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hd : IsRationalSecondLevel k V x t₁ t₂)
    (hlam : ¬ HasFiniteDistance V (adjoin k (Set.range x)) t₁) :
    HasTranscendentalApproximationType V (adjoin k (insert t₁ (Set.range x))) t₂ := by
  classical
  set Ω := AlgebraicClosure F
  obtain ⟨W, hW⟩ := Singularity.ValuationSubring.exists_comap_eq (L := Ω) V
  have harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y :=
    fun _ _ he hy => exists_valuation_pow_lt_of_comap_eq hW hV he hy
  have := T4TaylorBound.mulArchimedean_of_forall_pow_lt W harch
  have hkW : ∀ c : k, c ≠ 0 → W.valuation (algebraMap k Ω c) = 1 := fun c hc => by
    rw [IsScalarTower.algebraMap_apply k F Ω, ← valuation_eq_one_iff_of_comap_eq hW]
    exact T4TaylorBound.valuation_algebraMap_eq_one V hk hc
  -- The images of `x` in `Ω` have free values, and the henselization of `k(x)` is maximal.
  set y : Fin m → Ω := fun i => algebraMap F Ω (x i) with hy
  have hind : HasFreeValues W y := by
    intro a ha
    refine hd.1.2 a ?_
    rw [show laurentMonomial y a = algebraMap F Ω (laurentMonomial x a) from
      (map_laurentMonomial (algebraMap F Ω) x a).symm,
      ← valuation_eq_one_iff_of_comap_eq hW] at ha
    exact ha
  have hindy : AlgebraicIndependent k y :=
    (T5Bridge.IsValueIndependent.algebraicIndependent hk hd.1).map'
      (f := IsScalarTower.toAlgHom k F Ω) (fun a b hab => (algebraMap F Ω).injective hab)
  have hmax := isAlgebraicallyMaximalIn_henselization_of_hasFreeValues p hkW hindy hind
  have hBmap : (adjoin k (Set.range x)).map (IsScalarTower.toAlgHom k F Ω) =
      adjoin k (Set.range y) := by
    rw [adjoin_map, ← Set.range_comp]
    rfl
  rw [← hBmap] at hmax
  set B := (adjoin k (Set.range x)).map (IsScalarTower.toAlgHom k F Ω) with hB
  set E' := (adjoin k (insert t₁ (Set.range x))).map (IsScalarTower.toAlgHom k F Ω) with hE'
  have hle : B ≤ E' := map_mono _ (adjoin.mono k _ _ (Set.subset_insert _ _))
  -- The element `ι t₂` is transcendental over `k(x, t₁)` and over `k(x)`.
  have htE : Transcendental E' (algebraMap F Ω t₂) := transcendental_map hd.2.2.2.2.1
  have ht0 : Transcendental B (algebraMap F Ω t₂) :=
    Transcendental.of_ringHom_of_comp_eq (IntermediateField.inclusion hle) (RingHom.id Ω)
      (a := algebraMap F Ω t₂) htE (IntermediateField.inclusion_injective hle)
      (RingHom.ext fun _ => rfl)
  -- The element `t₂` has no best approximation in `k(x)`.
  have ht₂K : t₂ ∉ adjoin k (Set.range x) := fun h => hd.2.2.2.2.1
    (isAlgebraic_algebraMap
      (⟨t₂, adjoin.mono k _ _ (Set.subset_insert _ _) h⟩ : adjoin k (insert t₁ (Set.range x))))
  have hnbF := T5Isoclinic.hasNoBestApprox_of_isImmediateOver V le_top
    (T5ExchangeOfLevels.isImmediateOver_trans hd.2.1 hd.2.2.2.1) mem_top ht₂K
  have hnb : T5Isoclinic.HasNoBestApprox W.valuation B (algebraMap F Ω t₂) := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := (mem_map _).1 hz
    obtain ⟨a', ha', hlt⟩ := hnbF a ha
    refine ⟨algebraMap F Ω a', (mem_map _).2 ⟨a', ha', rfl⟩, ?_⟩
    have h' := (valuation_lt_iff_of_comap_eq hW (t₂ - a') (t₂ - a)).1 hlt
    rw [map_sub (algebraMap F Ω), map_sub (algebraMap F Ω)] at h'
    exact h'
  obtain ⟨cs, hcs⟩ := T5ExchangeTransType.exists_isTranscendentalPseudoLimit harch hmax ht0 hnb
  -- The field `k(x)` is dense in `k(x, t₁)`.
  have hlim := T5ExchangeOfLevels.adjoin_insert_le_limits hlam
  have hdense : ∀ z ∈ IntermediateField.extendScalars hle, IsValuationLimit B W z := by
    intro z hz w hw
    have hz' : z ∈ E' := hz
    obtain ⟨a, ha, rfl⟩ := (mem_map _).1 hz'
    obtain ⟨c', hc'0, hc'⟩ := T1CompleteCase.exists_valuation_algebraMap_le (K := F) W.valuation hw
    obtain ⟨c, hc, hlt⟩ := T1CompleteCase.mem_limits_iff.1 (hlim ha) (V.valuation c')
      ((Valuation.ne_zero_iff _).2 hc'0)
    refine ⟨⟨algebraMap F Ω c, (mem_map _).2 ⟨c, hc, rfl⟩⟩, lt_of_lt_of_le ?_ hc'⟩
    have h' := (valuation_lt_iff_of_comap_eq hW (a - c) c').1 hlt
    rw [map_sub] at h'
    exact h'
  have htH : Transcendental (IntermediateField.extendScalars hle) (algebraMap F Ω t₂) := htE
  have hpl := isTranscendentalPseudoLimit_of_transcendental _ hcs htH hdense
  have htt : HasTranscendentalApproximationType W (IntermediateField.extendScalars hle)
      (algebraMap F Ω t₂) :=
    T9ApproximationType.hasTranscendentalApproximationType_of_isTranscendentalPseudoLimit hpl
      fun a => hpl.exists_valuation_sub_lt_of_isAlgebraic (isAlgebraic_algebraMap a)
  have htt' : HasTranscendentalApproximationType W E' (algebraMap F Ω t₂) :=
    (hasTranscendentalApproximationType_congr (fun _ => Iff.rfl) _).1 htt
  exact (hasTranscendentalApproximationType_map_iff (f := IsScalarTower.toAlgHom k F Ω) hW).2 htt'

/-- **Proposition A3.1, the form with the algebraic type.** If `λ₁` is infinite, then the approximation type of `t₂` over `k(x, t₁)` is not algebraic. -/
theorem not_isAlgebraicApproximationType_of_not_hasFiniteDistance (p : ℕ) [Fact p.Prime]
    [IsAlgClosed k] [CharP k p] (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hd : IsRationalSecondLevel k V x t₁ t₂)
    (hlam : ¬ HasFiniteDistance V (adjoin k (Set.range x)) t₁) :
    ¬ IsAlgebraicApproximationType V (adjoin k (insert t₁ (Set.range x))) t₂ :=
  (hasTranscendentalApproximationType_of_not_hasFiniteDistance p hk hV hd hlam).2

/-- **Cell 1 has no data of algebraic type** (Proposition A3.1). In the data of Part T5-R, if the approximation type of `t₂` over `k(x, t₁)` is algebraic, then the distance `λ₁` of `t₁` from `k(x)` is finite. -/
theorem hasFiniteDistance_of_isAlgebraicApproximationType (p : ℕ) [Fact p.Prime]
    [IsAlgClosed k] [CharP k p] (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hd : IsRationalSecondLevel k V x t₁ t₂)
    (ha : IsAlgebraicApproximationType V (adjoin k (insert t₁ (Set.range x))) t₂) :
    HasFiniteDistance V (adjoin k (Set.range x)) t₁ :=
  not_not.1 fun hlam => not_isAlgebraicApproximationType_of_not_hasFiniteDistance p hk hV hd hlam ha

end CellOne

/-! ### Cell 3 and cell 4 -/

section Cells

variable {p : ℕ}

/-- **A good pair that generates `F` gives M(`F`)** (Volume 9, Corollary 3.59.11 and Theorem 9.5.10 of the handbook). In the data of Part T5-R, let `(u, v)` be a good pair that generates `F`. Then `F` has the property M. The proof takes `Ω = AlgebraicClosure F`, the exchange pair of Lemma L1, and `Singularity.T5SettingS.hasPropertyM_of_isExchangePair_holds`. -/
theorem hasPropertyM_of_isGeneratingGoodPair {k F : Type u} [Field k] [IsAlgClosed k] [CharP k p]
    [Field F] [Algebra k F] {V : ValuationSubring F} (hp : p.Prime)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1) {m : ℕ} {x : Fin m → F}
    {t₁ t₂ : F} (hd : IsRationalSecondLevel k V x t₁ t₂) {u v : F}
    (h : IsGeneratingGoodPair k V x u v) : HasPropertyM k V := by
  obtain ⟨W, hW⟩ := Singularity.ValuationSubring.exists_comap_eq (L := AlgebraicClosure F) V
  exact T5SettingS.hasPropertyM_of_isExchangePair_holds hp hW hk hV hd
    (isExchangePair_of_isGeneratingGoodPair hW h)

/-- **Cell 3 of the case of algebraic type** (Volume 9, Section 9.1, the table of the cells, of the handbook). In the data of Part T5-R with `λ₁ < ∞` and `t₂` of algebraic type over `k(x, t₁)`, let a good pair generate `F`. Then `F` has the property M.

This is a definition of a proposition, not an axiom. It is proved (`propertyMSecondLevelAlgebraicCellThree_holds`). -/
def PropertyMSecondLevelAlgebraicCellThree (p : ℕ) : Prop :=
  p.Prime → ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    (V : ValuationSubring F), (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsRationalSecondLevel k V x t₁ t₂ →
        HasFiniteDistance V (adjoin k (Set.range x)) t₁ →
        IsAlgebraicApproximationType V (adjoin k (insert t₁ (Set.range x))) t₂ →
        (∃ u v : F, IsGeneratingGoodPair k V x u v) → HasPropertyM k V

/-- **Cell 3 holds with no hypothesis** (Volume 9, Corollary 3.59.11 and Theorem 9.5.10 of the handbook). -/
theorem propertyMSecondLevelAlgebraicCellThree_holds (p : ℕ) :
    PropertyMSecondLevelAlgebraicCellThree.{u} p := by
  intro hp k F _ _ _ _ _ V hk hV m x t₁ t₂ hd _ _ ⟨u, v, huv⟩
  exact hasPropertyM_of_isGeneratingGoodPair hp hk hV hd huv

/-- **Cell 4 of the case of algebraic type** (Volume 9, Section 9.1, the table of the cells, and Theorem 9.5.10 of the handbook). In the data of Part T5-R with `λ₁ < ∞` and `t₂` of algebraic type over `k(x, t₁)`, let no good pair generate `F`. Then `F` has the property M.

This is a definition of a proposition, not an axiom. It is open. -/
def PropertyMSecondLevelAlgebraicCellFour (p : ℕ) : Prop :=
  p.Prime → ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    (V : ValuationSubring F), (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsRationalSecondLevel k V x t₁ t₂ →
        HasFiniteDistance V (adjoin k (Set.range x)) t₁ →
        IsAlgebraicApproximationType V (adjoin k (insert t₁ (Set.range x))) t₂ →
        (∀ u v : F, ¬ IsGeneratingGoodPair k V x u v) → HasPropertyM k V

/-- **The case of algebraic type is a statement about cell 4.** The statement `Singularity.PropertyMSecondLevelAlgebraic p` holds if and only if it holds on cell 4. Cell 1 has no data of algebraic type (Proposition A3.1), and cell 3 holds (Lemma L1). -/
theorem propertyMSecondLevelAlgebraic_iff_cellFour :
    PropertyMSecondLevelAlgebraic.{u} p ↔ PropertyMSecondLevelAlgebraicCellFour.{u} p := by
  constructor
  · intro h hp k F _ _ _ _ _ V hk hV m x t₁ t₂ hd _ ha _
    exact h hp k F V hk hV m x t₁ t₂ hd ha
  · intro h hp k F _ _ _ _ _ V hk hV m x t₁ t₂ hd ha
    have := Fact.mk hp
    have hlam := hasFiniteDistance_of_isAlgebraicApproximationType p hk hV hd ha
    by_cases hg : ∃ u v : F, IsGeneratingGoodPair k V x u v
    · obtain ⟨u, v, huv⟩ := hg
      exact hasPropertyM_of_isGeneratingGoodPair hp hk hV hd huv
    · exact h hp k F V hk hV m x t₁ t₂ hd hlam ha (fun u v huv => hg ⟨u, v, huv⟩)

end Cells

/-! ### The weak second level exchange -/

section Weak

variable {k F Ω : Type*} [Field k] [Field F] [Algebra k F] [Field Ω] [Algebra k Ω] [Algebra F Ω]
  [IsScalarTower k F Ω]

variable (k F) in
/-- **A datum of Theorem 9.4.6** (Volume 9 of the handbook). There are a subfield `B` of `F` and `η ∈ N₂ = F^h` with `F ⊆ h(ι B(η))`, with a finite distance of `η` from `(ι B)^ac`, and with M(`ι B(η)`). Theorem 9.4.6 (`Singularity.T5Assembly.DescentByPerturbation`, proved) gives M(`F`) from such a datum. -/
def IsDescentDatum (W : ValuationSubring Ω) : Prop :=
  ∃ (B : IntermediateField k F) (η : Ω),
    η ∈ henselization W.valuation (IsScalarTower.toAlgHom k F Ω).fieldRange ∧
    (IsScalarTower.toAlgHom k F Ω).fieldRange ≤
      henselization W.valuation (B.map (IsScalarTower.toAlgHom k F Ω) ⊔ adjoin k {η}) ∧
    HasFiniteAlgebraicDistance W (B.map (IsScalarTower.toAlgHom k F Ω)) η ∧
    HasPropertyM k (W.comap
      (algebraMap ↥(B.map (IsScalarTower.toAlgHom k F Ω) ⊔ adjoin k {η}) Ω))

/-- **The weak second level exchange** (WSLE, the statement "(C) or a datum of Theorem 9.4.6" of the research note A3). In the data of Part T5-R with `λ₁ < ∞` and with `t₂` of algebraic type over `k(x, t₁)`, the closure form (C) of Target T4 holds for some `t ∈ Ω` (`Singularity.T4ClosureForm.IsCompleteOverFirstLevelIn`), or there is a datum of Theorem 9.4.6 (`IsDescentDatum`).

This is a definition of a proposition, not an axiom. It is open. It follows from SLE (`weakSecondLevelExchange_of_secondLevelExchange`), but SLE is false at `τ = 1` (handbook Theorem 9.71.8), so this gives nothing. -/
def WeakSecondLevelExchange (p : ℕ) : Prop :=
  p.Prime → ∀ (k F Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] [Algebra k Ω]
    [IsScalarTower k F Ω] (V : ValuationSubring F) (W : ValuationSubring Ω),
    W.comap (algebraMap F Ω) = V → (∀ a : k, algebraMap k F a ∈ V) → ringKrullDim V = 1 →
      ∀ (m : ℕ) (x : Fin m → F) (t₁ t₂ : F), IsRationalSecondLevel k V x t₁ t₂ →
        HasFiniteDistance V (adjoin k (Set.range x)) t₁ →
        IsAlgebraicApproximationType V (adjoin k (insert t₁ (Set.range x))) t₂ →
          (∃ t : Ω, T4ClosureForm.IsCompleteOverFirstLevelIn k V W x t) ∨ IsDescentDatum k F W

variable [IsAlgClosed Ω] [Algebra.IsAlgebraic F Ω] {V : ValuationSubring F}
  {W : ValuationSubring Ω} {m : ℕ} {x : Fin m → F} {t₁ t₂ : F}

/-- **The closure form from a dense element** (Volume 9, Lemma 3.57.1, with Corollary 9.4.8 of the handbook). In the data of Part T5-R, let `F ⊆ h(k(x, w)(η))` in `Ω`, and let `η` be dense over `k(x, w)`. Then the closure form (C) of Target T4 holds for `ι w`: `k(x, w)` is immediate over `k(x)` because `F` is, `ι F` is in the closure of `k(x, w)`, and `ι w ∈ ι F`. -/
theorem isCompleteOverFirstLevelIn_of_dense (hW : W.comap (algebraMap F Ω) = V)
    (hV : ringKrullDim V = 1) (hd : IsRationalSecondLevel k V x t₁ t₂) {w : F} {η : Ω}
    (hle : (IsScalarTower.toAlgHom k F Ω).fieldRange ≤
      henselization W.valuation (baseIn k Ω x w ⊔ adjoin k {η}))
    (hη : ¬ HasFiniteDistance W (baseIn k Ω x w) η) :
    T4ClosureForm.IsCompleteOverFirstLevelIn k V W x (algebraMap F Ω w) := by
  have harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y :=
    fun _ _ he hy => exists_valuation_pow_lt_of_comap_eq hW hV he hy
  have hK0map : (adjoin k (Set.range x)).map (IsScalarTower.toAlgHom k F Ω) =
      adjoin k (Set.range (algebraMap F Ω ∘ x)) := by
    rw [adjoin_map, ← Set.range_comp]
    rfl
  have hb : (adjoin k (insert w (Set.range x))).map (IsScalarTower.toAlgHom k F Ω) =
      adjoin k (insert (algebraMap F Ω w) (Set.range (algebraMap F Ω ∘ x))) :=
    T5SettingS.baseIn_eq x w
  refine ⟨hd.1, ?_, fun a z hz => ?_, fun z hz => ⟨w, ?_⟩⟩
  · have hF := T5ExchangeOfLevels.isImmediateOver_mono
      (T5ExchangeOfLevels.isImmediateOver_trans hd.2.1 hd.2.2.2.1)
      (le_top : adjoin k (insert w (Set.range x)) ≤ ⊤)
    have h2 := isImmediateOver_map hW hF
    rw [hK0map, hb] at h2
    exact h2
  · have hnd := T5SettingS.not_hasFiniteDistance_of_mem_henselization harch
      (hle (show algebraMap F Ω a ∈ _ from AlgHom.mem_fieldRange.2 ⟨a, rfl⟩)) hη
    obtain ⟨c, hc, hlt⟩ := T1CompleteCase.mem_limits_iff.1
      (T5ExchangeOfLevels.not_hasFiniteDistance_iff.1 hnd) (W.valuation z)
      ((Valuation.ne_zero_iff _).2 hz)
    rw [T5SettingS.baseIn_eq] at hc
    exact ⟨c, hc, hlt⟩
  · rw [sub_self, map_zero]
    exact zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hz)

omit [IsAlgClosed Ω] [Algebra.IsAlgebraic F Ω] in
/-- The fields `k(x, v₀)(ι u - ι v₀)` and `k(x, u)(ι v₀)` of `Ω` are equal. -/
theorem baseIn_sup_sub_eq (x : Fin m → F) (u v₀ : F) :
    baseIn k Ω x v₀ ⊔ adjoin k {algebraMap F Ω u - algebraMap F Ω v₀} =
      baseIn k Ω x u ⊔ adjoin k {algebraMap F Ω v₀} := by
  have heqF : adjoin k (insert (u - v₀) (insert v₀ (Set.range x))) =
      adjoin k (insert v₀ (insert u (Set.range x))) := by
    apply le_antisymm
    · rw [adjoin_le_iff, Set.insert_subset_iff, Set.insert_subset_iff]
      refine ⟨sub_mem (subset_adjoin k _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
        (subset_adjoin k _ (Set.mem_insert _ _)), subset_adjoin k _ (Set.mem_insert _ _),
        fun z hz => subset_adjoin k _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hz))⟩
    · rw [adjoin_le_iff, Set.insert_subset_iff, Set.insert_subset_iff]
      refine ⟨subset_adjoin k _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)), ?_,
        fun z hz => subset_adjoin k _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hz))⟩
      have h := add_mem (subset_adjoin k (insert (u - v₀) (insert v₀ (Set.range x)))
        (Set.mem_insert (u - v₀) _))
        (subset_adjoin k _ (Set.mem_insert_of_mem _ (Set.mem_insert v₀ (Set.range x))))
      rwa [sub_add_cancel] at h
  rw [show algebraMap F Ω u - algebraMap F Ω v₀ = IsScalarTower.toAlgHom k F Ω (u - v₀) from
      (map_sub (algebraMap F Ω) u v₀).symm,
    show algebraMap F Ω v₀ = IsScalarTower.toAlgHom k F Ω v₀ from rfl, baseIn_sup_eq_map,
    baseIn_sup_eq_map, heqF]

end Weak

/-! ### SLE gives WSLE -/

section Exchange

variable {p : ℕ}

/-- **An exchange pair gives (C) or a datum of Theorem 9.4.6** (Volume 9, Proposition 9.46.1, part 2, of the handbook). In the data of Part T5-R with `λ₁ < ∞`, let `(u, v)` be an exchange pair. If `v ∉ ι F`, then `(k(x, u), v)` is a datum of Theorem 9.4.6, with M(`k(x, u, v)`) from Corollaries 9.4.21 and 9.4.22. If `v = ι v₀` and the good element (`v` over `k(x, u)`, or `ι u - v` over `k(x, v₀)`) is of transcendental type, then the same pair, or `(k(x, v₀), ι u - v)`, is a datum of Theorem 9.4.6 (Lemma 9.4.1). If the good element is dense, then the closure form (C) holds for `ι u`, or for `v`. -/
theorem closure_or_isDescentDatum_of_isExchangePair {k F Ω : Type u} [Field k] [IsAlgClosed k]
    [CharP k p] [Field F] [Algebra k F] [Field Ω] [IsAlgClosed Ω] [Algebra F Ω]
    [Algebra.IsAlgebraic F Ω] [Algebra k Ω] [IsScalarTower k F Ω] {V : ValuationSubring F}
    {W : ValuationSubring Ω} (hp : p.Prime) (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1) {m : ℕ} {x : Fin m → F}
    {t₁ t₂ : F} (hd : IsRationalSecondLevel k V x t₁ t₂)
    (hlam : HasFiniteDistance V (adjoin k (Set.range x)) t₁) {u : F} {v : Ω}
    (hpair : IsExchangePair k W x u v) :
    (∃ t : Ω, T4ClosureForm.IsCompleteOverFirstLevelIn k V W x t) ∨ IsDescentDatum k F W := by
  have hbase := (T5Descent.t5DescentHypotheses_holds p).exchangeBase hp k F Ω V W hW hk hV m x
    t₁ t₂ hd hlam u v hpair
  obtain ⟨hvN, -, hle, hgood, hfin⟩ := hpair
  have harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y :=
    fun _ _ he hy => exists_valuation_pow_lt_of_comap_eq hW hV he hy
  by_cases hvF : v ∈ (IsScalarTower.toAlgHom k F Ω).fieldRange
  · obtain ⟨v₀, hv₀⟩ := AlgHom.mem_fieldRange.1 hvF
    replace hv₀ : algebraMap F Ω v₀ = v := hv₀
    subst hv₀
    rcases hgood with hg | hg
    · -- Case (a): `ι v₀` is good over `k(x, u)`.
      by_cases hfd : HasFiniteDistance W (baseIn k Ω x u) (algebraMap F Ω v₀)
      · obtain ⟨-, hdist⟩ := T5SettingS.transcendental_and_hasFiniteAlgebraicDistance harch hfd
          (hg.resolve_left (not_not.2 hfd))
        exact Or.inr ⟨adjoin k (insert u (Set.range x)), algebraMap F Ω v₀, hvN, hle, hdist,
          hbase.1⟩
      · exact Or.inl ⟨_, isCompleteOverFirstLevelIn_of_dense hW hV hd hle hfd⟩
    · -- Case (b): `ι u - ι v₀` is good over `k(x, v₀)`.
      rw [← T5SettingS.baseIn_eq] at hg
      have hsup := baseIn_sup_sub_eq (k := k) (Ω := Ω) x u v₀
      have hle' : (IsScalarTower.toAlgHom k F Ω).fieldRange ≤ henselization W.valuation
          (baseIn k Ω x v₀ ⊔ adjoin k {algebraMap F Ω u - algebraMap F Ω v₀}) := by
        rw [hsup]
        exact hle
      by_cases hfd : HasFiniteDistance W (baseIn k Ω x v₀) (algebraMap F Ω u - algebraMap F Ω v₀)
      · obtain ⟨-, hdist⟩ := T5SettingS.transcendental_and_hasFiniteAlgebraicDistance harch hfd
          (hg.resolve_left (not_not.2 hfd))
        refine Or.inr ⟨adjoin k (insert v₀ (Set.range x)), algebraMap F Ω u - algebraMap F Ω v₀,
          ?_, hle', hdist, ?_⟩
        · rw [← map_sub]
          exact algebraMap_mem_henselization (u - v₀)
        · show HasPropertyM k (W.comap (algebraMap
            ↥(baseIn k Ω x v₀ ⊔ adjoin k {algebraMap F Ω u - algebraMap F Ω v₀}) Ω))
          rw [hsup]
          exact hbase.1
      · exact Or.inl ⟨_, isCompleteOverFirstLevelIn_of_dense hW hV hd hle' hfd⟩
  · -- The element `v` is not in `ι F`: the datum `(k(x, u), v)`.
    exact Or.inr ⟨adjoin k (insert u (Set.range x)), v, hvN, hle, hfin hvF, hbase.1⟩

/-- **SLE gives WSLE.** An exchange pair gives (C) or a datum of Theorem 9.4.6 (`closure_or_isDescentDatum_of_isExchangePair`).

vacuous: the hypothesis is false (handbook Theorem 9.71.8). -/
theorem weakSecondLevelExchange_of_secondLevelExchange (hE : SecondLevelExchange.{u} p) :
    WeakSecondLevelExchange.{u} p := by
  intro hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hd hlam ha
  obtain ⟨u, v, hpair⟩ := hE hp k F Ω V W hW hk hV m x t₁ t₂ hd hlam ha
  exact closure_or_isDescentDatum_of_isExchangePair hp hW hk hV hd hlam hpair

/-- **WSLE gives the case of algebraic type** (box A3 of the plan in a conditional form). The closure form (C) gives M(`F`) by Target T4 (`Singularity.T4Final.propertyMCompleteFirstLevelClosure_holds`), and a datum of Theorem 9.4.6 gives M(`F`) by the descent (`Singularity.T5Descent.t5DescentHypotheses_holds`). Cell 1 has no data of algebraic type (Proposition A3.1). This is not a proof of the case of algebraic type: the statement WSLE is not proved. -/
theorem propertyMSecondLevelAlgebraic_of_weakSecondLevelExchange
    (hE : WeakSecondLevelExchange.{u} p) : PropertyMSecondLevelAlgebraic.{u} p := by
  intro hp k F _ _ _ _ _ V hk hV m x t₁ t₂ hd ha
  have := Fact.mk hp
  have hlam := hasFiniteDistance_of_isAlgebraicApproximationType p hk hV hd ha
  obtain ⟨W, hW⟩ := Singularity.ValuationSubring.exists_comap_eq (L := AlgebraicClosure F) V
  rcases hE hp k F (AlgebraicClosure F) V W hW hk hV m x t₁ t₂ hd hlam ha with
    ⟨t, hC⟩ | ⟨B, η, hηN, hle, hdist, hM⟩
  · exact T4Final.propertyMCompleteFirstLevelClosure_holds p hp k F (AlgebraicClosure F)
      (isFunctionField hd) V hk hV W hW m 2 x t (pos_of_isRationalSecondLevel hk hV hd)
      (by norm_num) (trdeg_eq hk hd) hC
  · exact (T5Descent.t5DescentHypotheses_holds p).descent hp k F (AlgebraicClosure F) V W hW hk
      hV (isFunctionField hd) B η hηN (T5SettingS.transcendental_of_hasFiniteAlgebraicDistance hdist)
      hle hdist hM

end Exchange

end T5CellThree

end Singularity
