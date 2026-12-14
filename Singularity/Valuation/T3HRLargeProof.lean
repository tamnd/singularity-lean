/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3StepUpLink
import Singularity.Valuation.T3RankOneDim
import Singularity.Valuation.T3CompletionRegime
import Singularity.Valuation.T3CompletionAlgClosed
import Singularity.Valuation.T3KnafKuhlmannFromStability
import Singularity.Valuation.T1PBasisExists

/-!
# HR in the case `d = r + 1` from (UP)

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box B7c of the proof tree. It proves Theorem 7.4.27, part 4, of Volume 9 of the handbook (Theorem 6.11.10, part 4) in the setting of `HRLarge`: the statement (UP`_r`) gives HR(`K`) when the completion of `K` has the `p`-degree `p ^ (r + 1)`. The corrected theorem of Temkin (`TemkinSplitDiscOver`) and the theorem of Knaf and Kuhlmann are the named hypotheses.

## Main results

* `Singularity.T3HRLargeProof.topologicalClosure_map_iterateFrobenius`: the closure of `C^{p^n}` is the image of the closure of `C` under `u ↦ u ^ p ^ n`.
* `Singularity.T3HRLargeProof.exists_isDenseCoordinates_descent`: the descent in the tower `E_n` of Lemma 7.4.21. If the closure of `E_N` has a rational coordinate system, then the closure of `E_0 = K` has one.
* `Singularity.T3HRLargeProof.exists_isDenseCoordinates_of_temkin`: Theorem 7.4.27, part 4, in a complete field. The closure of `K` has a rational coordinate system.
* `Singularity.T3HRLargeProof.hasRationalHenselianSubfield_of_isAnalyticCompletion`: HR(`K`) in the setting of Target T3 when `d = r + 1`.
* `Singularity.T3HRLargeProof.hrLargeOfStep_of_temkinOver`: the named statement `HRLargeOfStep p r` from `TemkinSplitDiscOver p` and `KnafKuhlmannTrivialBase`.
* `Singularity.T3HRLargeProof.hrLargeOfStep_holds`: the same statement from `TemkinSplitDisc p` and `KnafKuhlmannTrivialBase`, through `temkinSplitDiscOver_of_temkinSplitDisc`. This is the form of box B7c.
* `Singularity.T3HRLargeProof.hrLargeOfStep_of_abhyankarDefectless`: the same statement from `TemkinSplitDiscOver p` and `AbhyankarDefectless`.
* `Singularity.T3HRLargeProof.hrLargeOfStep_of_temkinOver_rankOne`: the same statement from `TemkinSplitDiscOver p` and the form in rank one `KnafKuhlmannTrivialBaseRankOne` of the theorem of Knaf and Kuhlmann. `T3RankOneDefectless.lean` proves this form, so `HRLargeOfStep p r` needs only `TemkinSplitDiscOver p`.

## The proof

Let `Ω'` be the completion of `Ω`. It is algebraically closed by Proposition 7.3.18, and `k' ⊆ Ω'` is the image of `k`. Let `F` be the image of `K` in `Ω'`. By Lemma 7.2.3, the closure of `F` has the `p`-degree `p ^ (r + 1)`.

1. Proposition 7.4.23, part 2, gives an admissible family `(z, t)` of `K`: the values of the `z_i` are free and `(t, z)` is a `p`-basis of `K`. So `K` is separable over `k(z, t)`, and `(z, t)` is algebraically independent.
2. Theorem 7.4.19 gives `n` and HR(`E_n`) with the elements `(y ^ {p ^ n}, T' ^ {p ^ n})`. Here `E_n = K^{p^n}(z)` is the field of Lemma 7.4.21. The henselization of `k(y ^ {p ^ n}, T' ^ {p ^ n})` lies in its closure (Lemma 3.52.1, part 1). So the closure of `E_n` has a rational coordinate system, in the form of Theorem 7.4.9, part 1.
3. By Lemma 7.4.12, part 1, each closure of `E_j` has the `p`-degree `p ^ (r + 1)`. By Lemma 7.4.21, `E_j = E_{j + 1}(t ^ {p ^ j})`, and `t ^ {p ^ j} ∉ E_{j + 1}`. So `E_j ^ p = E_{j + 1} ^ p(g)` with `g = t ^ {p ^ {j + 1}} ∈ E_{j + 1}`, and `g` is not a `p`-th power in `E_{j + 1}`. Theorem 7.4.27, part 2 (`T3StepUpLink.exists_isDenseCoordinates_closure`), and Lemma 7.4.12, part 4, give a rational coordinate system of the closure of `E_j` from one of the closure of `E_{j + 1}`. The descent ends at `E_0 = K`.
4. The closure `L` of `F` is a completion of `K` with `[L : L^p] = p ^ (r + 1)`, and `k(ζ)` is dense in `L`. Corollary 7.4.7 (`T3RationalDense.hasRationalHenselianSubfield_of_dense_completion`) gives HR(`K`).

## The scope

* The corrected theorem of Temkin (`T3QuotedInputs.TemkinSplitDiscOver`) and the theorem of Knaf and Kuhlmann (`T3QuotedInputs.KnafKuhlmannTrivialBase`) stay named hypotheses. The old statement `TemkinSplitDisc` is false as stated (see `T3QuotedInputs`), so `hrLargeOfStep_holds` is a weaker result than `hrLargeOfStep_of_temkinOver`. They are quoted from [Tem13, Theorem 3.2.6] and [KK05, Theorem 3.4]. `T3KnafKuhlmannFromStability` gives the second one from `AbhyankarDefectless`.
* The statement (UP`_r`) (`StepByPthRootProblem p r`) is the premise of `HRLargeOfStep`. `Singularity.T3StepByPthRootProof.stepByPthRootProblem_holds` proves it for each `r` (#1035).
* `Singularity.T3Main.temkinSplitDiscOver_holds` proves `TemkinSplitDiscOver` (Volume 9, Theorem 7.4.47, part 2, #1065), and Target T3 uses `KnafKuhlmannTrivialBase` only in rank one, where `T3RankOneDefectless` proves it.
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it.

## References

* The handbook, Volume 9, Section 7.2: Lemma 7.2.3 and Proposition 7.3.18.
* The handbook, Volume 9, Section 7.4: Corollary 7.4.7, Theorem 7.4.9, part 1, Lemma 7.4.12, parts 1 and 4, Theorem 7.4.19, Lemma 7.4.21, Proposition 7.4.23, part 2, and Theorem 7.4.27, parts 2 and 4.
* The handbook, Volume 9, Section 6.11: Theorem 6.11.10, part 4.
-/

open scoped NNReal

open IntermediateField

open Singularity.Algebra (IsPBasis pMonomial)

namespace Singularity

namespace T3HRLargeProof

open T1DescentAssembly T2Assembly T3Assembly T3QuotedInputs T3CompletionDegree T3ClosurePDegree
  T3PDegreeAtMostM T3StepUpLink T3InseparableBase T3SeparableTower T3FrobeniusLink T3BaseChangeHR

universe u

/-! ### The `p`-degree of an image -/

section Map

variable {p : ℕ}

/-- **The `p`-degree of an image.** An injective map of fields keeps the `p`-degree of a subfield: `[f(C) : f(C)^p] = [C : C^p]`. -/
theorem pDegree_map {Ω Ω' : Type*} [Field Ω] [Field Ω'] (f : Ω →+* Ω') (C : Subfield Ω) :
    pDegree (C.map f) p = pDegree C p := by
  have h : (f.comp C.subtype).fieldRange = C.map f := by
    rw [← RingHom.map_fieldRange, Subfield.fieldRange_subtype]
  rw [← h]
  exact (T3CompletionEmbedding.pDegree_eq_of_ringEquiv
    (f.comp C.subtype).rangeRestrictFieldEquiv).symm

end Map

/-! ### Closures and the map `u ↦ u ^ p ^ n` -/

section Frobenius

variable {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0] [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial]
  [IsAlgClosed Ω] {p : ℕ} [hp : Fact p.Prime] [CharP Ω p]

/-- **The closure of `C^{p^n}`** (Volume 9, Lemma 7.4.12, part 1, of the handbook, a step). The closure of the image of `C` under `u ↦ u ^ p ^ n` is the image of the closure of `C`. The map is continuous, and `v (u - c) ^ {p ^ n} = v (u ^ {p ^ n} - c ^ {p ^ n})`. -/
theorem topologicalClosure_map_iterateFrobenius (C : Subfield Ω) (n : ℕ) :
    (C.map (iterateFrobenius Ω p n)).topologicalClosure =
      C.topologicalClosure.map (iterateFrobenius Ω p n) := by
  apply le_antisymm
  · intro w hw
    rw [← SetLike.mem_coe, coe_topologicalClosure, mem_closure_iff_valuation] at hw
    set u := (iterateFrobeniusEquiv Ω p n).symm w with hu
    have hwu : u ^ p ^ n = w := by
      rw [← T3FrobeniusLink.frobeniusEquiv_apply, hu, RingEquiv.apply_symm_apply]
    refine Subfield.mem_map.2 ⟨u, ?_, by rw [iterateFrobenius_def, hwu]⟩
    rw [← SetLike.mem_coe, coe_topologicalClosure, mem_closure_iff_valuation]
    intro ε hε
    obtain ⟨y, hy, hlt⟩ := hw (ε ^ p ^ n) (pow_pos hε _)
    obtain ⟨c, hc, rfl⟩ := Subfield.mem_map.1 hy
    refine ⟨c, hc, ?_⟩
    rw [← hwu, iterateFrobenius_def, ← sub_pow_char_pow, map_pow] at hlt
    exact (pow_lt_pow_iff_left₀ zero_le zero_le (pow_ne_zero n hp.out.ne_zero)).1 hlt
  · intro w hw
    obtain ⟨z, hz, rfl⟩ := Subfield.mem_map.1 hw
    rw [← SetLike.mem_coe, coe_topologicalClosure] at hz ⊢
    exact map_mem_closure (f := fun z : Ω => z ^ p ^ n) (continuous_pow _) hz fun a ha =>
      Subfield.mem_map.2 ⟨a, ha, rfl⟩

end Frobenius

/-! ### The tower `E_n` in `Ω` -/

section Tower

variable {Ω : Type*} [Field Ω] {p : ℕ} [hp : Fact p.Prime] [CharP Ω p] {K : Type*} [Field K]
  [CharP K p] {m : ℕ}

/-- **The image of `E_n`** (Volume 9, Section 7.4 of the handbook, before Lemma 7.4.12). Let `F` be the image of `K` in `Ω`. Then the field `F^{p^n}(x)` of `T3BaseChangeHR` is the image of the field `E_n = K^{p^n}(z)` of `T3InseparableBase`, for `x = φ ∘ z`. -/
theorem fieldEn_eq_map_towerField {k : Subfield Ω} (φ : K →+* Ω) {F : IntermediateField k Ω}
    (hF : F.toSubfield = φ.fieldRange) (z : Fin m → K) (n : ℕ) :
    fieldEn p F (fun i => φ (z i)) n = (towerField p z n).map φ := by
  have hpow : φ.fieldRange.map (iterateFrobenius Ω p n) = (powField (K := K) p n).map φ := by
    rw [powField, RingHom.map_fieldRange, RingHom.map_fieldRange]
    congr 1
    ext a
    simp [iterateFrobenius_def, map_pow]
  rw [fieldEn, towerField, RingHom.map_field_closure, Set.image_union, hF, hpow, Subfield.coe_map,
    ← Set.range_comp]
  rfl

/-- **The Frobenius map and an image.** `φ(E)^p = φ(E^p)`. -/
theorem map_map_frobenius (φ : K →+* Ω) (E : Subfield K) :
    (E.map φ).map (frobenius Ω p) = (E.map (frobenius K p)).map φ := by
  rw [Subfield.map_map, Subfield.map_map]
  congr 1
  ext a
  simp [frobenius_def, map_pow]

end Tower

/-! ### The descent in the tower -/

section Descent

variable {Ω : Type u} [Field Ω] [Valued Ω ℝ≥0] [CompleteSpace Ω] [IsAlgClosed Ω]
  [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial] {p : ℕ} [hp : Fact p.Prime] [CharP Ω p]
  {k : Subfield Ω} [IsAlgClosed k] {m : ℕ} {K : Type*} [Field K] [CharP K p]

/-- **The descent in the tower `E_n`** (Volume 9, Theorem 7.4.27, part 4, of the handbook, the induction step, with Lemma 7.4.21 and Lemma 7.4.12, part 4). Assume (UP`_m`) with `m > 0`, let the values of `k` be `1`, let `k` be the residue field of `Ω`, and let no `m + 1` nonzero elements of `Ω` have free values. Let `φ : K → Ω` be a map of fields whose image contains `k`, and let `(z, t)` with `z ∈ K ^ m` generate `K` over `K^p` with `[K : K^p] = p ^ (m + 1)`. Let the value of `φ (z_0)` be not `0` and not `1`, and let each closure of `φ (E_j)` have the `p`-degree `p ^ (m + 1)`. If the closure of `φ (E_N)` has a rational coordinate system, then the closure of `φ (K)` has one.

The step from `E_{j + 1}` to `E_j` is Theorem 7.4.27, part 2, for `L = φ (E_{j + 1})` and `g = φ (t ^ {p ^ {j + 1}})`, with Lemma 7.4.12, part 4. Lemma 7.4.21 gives `E_j = E_{j + 1}(t ^ {p ^ j})` and `t ^ {p ^ j} ∉ E_{j + 1}`. -/
theorem exists_isDenseCoordinates_descent (hUP : StepByPthRootProblem.{u} p m) (hm : 0 < m)
    (hk : ∀ c : k, c ≠ 0 → Valued.v (c : Ω) = 1)
    (hres : ∀ a : Ω, Valued.v a = 1 → ∃ c : k, Valued.v (a - c) < 1)
    (hrank : ∀ e : Fin (m + 1) → Ω, (∀ i, e i ≠ 0) →
      ∃ a : Fin (m + 1) → ℤ, a ≠ 0 ∧ ∏ i, Valued.v (e i) ^ a i = 1)
    (φ : K →+* Ω) (hkφ : k ≤ φ.fieldRange) {z : Fin m → K} {t : K}
    (hgen : Subfield.closure ((pthPowers K p : Set K) ∪ insert t (Set.range z)) = ⊤)
    (hK : pDegree K p = p ^ (m + 1))
    (hzv : Valued.v (φ (z ⟨0, hm⟩)) ≠ 0 ∧ Valued.v (φ (z ⟨0, hm⟩)) ≠ 1)
    (hd : ∀ j, pDegree ((towerField p z j).map φ).topologicalClosure p = p ^ (m + 1)) (N : ℕ)
    {ζ : Fin (m + 1) → Ω}
    (hζ : IsDenseCoordinates k ((towerField p z N).map φ).topologicalClosure ζ) :
    ∃ ζ' : Fin (m + 1) → Ω, IsDenseCoordinates k φ.fieldRange.topologicalClosure ζ' := by
  induction N generalizing ζ with
  | zero =>
    rw [towerField_zero, ← RingHom.fieldRange_eq_map] at hζ
    exact ⟨ζ, hζ⟩
  | succ j ih =>
    have hlink := towerField_link_of_closure_eq_top hgen hK j
    have hlink' := towerField_link_of_closure_eq_top hgen hK (j + 1)
    set L := (towerField p z (j + 1)).map φ with hLdef
    have hkL : k ≤ L := by
      intro c hc
      obtain ⟨d, hdc⟩ := IsAlgClosed.exists_pow_nat_eq (⟨c, hc⟩ : k)
        (pow_pos hp.out.pos (j + 1))
      obtain ⟨e, he⟩ := RingHom.mem_fieldRange.1 (hkφ d.2)
      refine Subfield.mem_map.2 ⟨e ^ p ^ (j + 1), powField_le_towerField _ (pow_mem_powField _ e),
        ?_⟩
      rw [map_pow, he]
      exact congrArg Subtype.val hdc
    have hLv : ∃ a ∈ L, Valued.v a ≠ 0 ∧ Valued.v a ≠ 1 :=
      ⟨_, Subfield.mem_map.2 ⟨_, mem_towerField _ ⟨0, hm⟩, rfl⟩, hzv⟩
    have hL : pDegree L p = p ^ (m + 1) := by
      rw [pDegree_eq_relfinrank, hLdef, map_map_frobenius, Subfield.relfinrank_map_map]
      exact hlink'.2.2.1
    have hg : φ (t ^ p ^ (j + 1)) ∈ L :=
      Subfield.mem_map.2 ⟨_, powField_le_towerField _ (pow_mem_powField _ t), rfl⟩
    have hgp : ∀ b ∈ L, b ^ p ≠ φ (t ^ p ^ (j + 1)) := by
      intro b hb hbg
      obtain ⟨b', hb', rfl⟩ := Subfield.mem_map.1 hb
      rw [← map_pow] at hbg
      have hb'p := φ.injective hbg
      have hb't : b' = t ^ p ^ j := frobenius_inj K p (by
        rw [frobenius_def, frobenius_def, hb'p, ← pow_mul, ← pow_succ])
      exact hlink.2.2.2.1 (hb't ▸ hb')
    obtain ⟨ζ', hζ'⟩ :=
      exists_isDenseCoordinates_closure hUP hm hk hres hrank hkL hLv hL (hd (j + 1)) hζ hg hgp
    have hE : Subfield.closure (insert (φ (t ^ p ^ (j + 1))) (L.map (frobenius Ω p) : Set Ω)) =
        ((towerField p z j).map φ).map (frobenius Ω p) := by
      conv_rhs => rw [hlink.2.2.2.2.1]
      rw [RingHom.map_field_closure, RingHom.map_field_closure, Set.image_insert_eq,
        Set.image_insert_eq, Subfield.coe_map, Subfield.coe_map, frobenius_def, ← map_pow,
        ← pow_mul, ← pow_succ]
    rw [hE] at hζ'
    exact ih hζ'.of_map_frobenius

end Descent

/-! ### Theorem 7.4.27, part 4, in a complete field -/

section Complete

variable {Ω : Type u} [Field Ω] [Valued Ω ℝ≥0] [CompleteSpace Ω] [IsAlgClosed Ω]
  [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial] {p : ℕ} [hp : Fact p.Prime] [CharP Ω p]
  {k : Subfield Ω} [IsAlgClosed k] {m : ℕ} {K : Type*} [Field K] [CharP K p]

/-- **Theorem 7.4.27, part 4, in a complete field, from the form in rank one of the theorem of Knaf and Kuhlmann** (Volume 9 of the handbook, which is Theorem 6.11.10, part 4, with Theorem 7.4.19). This is `exists_isDenseCoordinates_of_temkin` with `KnafKuhlmannTrivialBaseRankOne` in place of `KnafKuhlmannTrivialBase`. The valuation of `Ω` has values in `ℝ≥0`, so the form in rank one is sufficient. -/
theorem exists_isDenseCoordinates_of_temkin_rankOne (hT : TemkinSplitDiscOver.{u} p)
    (hKK : KnafKuhlmannTrivialBaseRankOne.{u}) (hUP : StepByPthRootProblem.{u} p m) (hm : 0 < m)
    (hk : ∀ c : k, c ≠ 0 → Valued.v (c : Ω) = 1)
    (hres : ∀ a : Ω, Valued.v a = 1 → ∃ c : k, Valued.v (a - c) < 1)
    (hrank : ∀ e : Fin (m + 1) → Ω, (∀ i, e i ≠ 0) →
      ∃ a : Fin (m + 1) → ℤ, a ≠ 0 ∧ ∏ i, Valued.v (e i) ^ a i = 1)
    (φ : K →+* Ω) {F : IntermediateField k Ω} (hF : F.toSubfield = φ.fieldRange) (hFfg : F.FG)
    {z : Fin m → K} {t : K}
    (hgen : Subfield.closure ((pthPowers K p : Set K) ∪ insert t (Set.range z)) = ⊤)
    (hK : pDegree K p = p ^ (m + 1)) (hz0 : ∀ i, z i ≠ 0)
    (hfree : HasFreeValues (Valued.v : Valuation Ω ℝ≥0).valuationSubring fun i => φ (z i))
    (hind : AlgebraicIndependent k (pairFamily (fun i => φ (z i)) (φ t)))
    (hsep : ∀ a ∈ F, IsSeparable (adjoin k (insert (φ t) (Set.range fun i => φ (z i)))) a)
    (htor : ∀ a ∈ F, a ≠ 0 → ∃ N : ℕ, 0 < N ∧ ∃ b ∈ genField k (fun i => φ (z i)),
      (Valued.v : Valuation Ω ℝ≥0).valuationSubring.valuation (a ^ N) =
        (Valued.v : Valuation Ω ℝ≥0).valuationSubring.valuation b)
    (hd : pDegree F.toSubfield.topologicalClosure p = p ^ (m + 1)) :
    ∃ ζ : Fin (m + 1) → Ω, IsDenseCoordinates k φ.fieldRange.topologicalClosure ζ := by
  set x : Fin m → Ω := fun i => φ (z i) with hxdef
  have hequiv : (Valued.v : Valuation Ω ℝ≥0).IsEquiv
      (Valued.v : Valuation Ω ℝ≥0).valuationSubring.valuation :=
    Valuation.isEquiv_valuation_valuationSubring _
  have hmemF : ∀ a : K, φ a ∈ F := fun a => by
    change φ a ∈ F.toSubfield
    rw [hF]
    exact RingHom.mem_fieldRange.2 ⟨a, rfl⟩
  have hxF : ∀ i, x i ∈ F := fun i => hmemF (z i)
  have hx0 : ∀ i, x i ≠ 0 := fun i => (map_ne_zero φ).2 (hz0 i)
  have hkS : ∀ c : k, c ≠ 0 →
      (Valued.v : Valuation Ω ℝ≥0).valuationSubring.valuation (algebraMap k Ω c) = 1 :=
    fun c hc => hequiv.eq_one_iff_eq_one.1 (hk c hc)
  have hresS : ∀ a ∈ (Valued.v : Valuation Ω ℝ≥0).valuationSubring, ∃ c : k,
      (Valued.v : Valuation Ω ℝ≥0).valuationSubring.valuation (a - algebraMap k Ω c) < 1 := by
    intro a ha
    have ha' : Valued.v a ≤ 1 := ha
    rcases ha'.lt_or_eq with hlt | heq
    · refine ⟨0, ?_⟩
      rw [map_zero, sub_zero]
      exact (Valuation.isEquiv_iff_val_lt_one.mp hequiv).mp hlt
    · obtain ⟨c, hc⟩ := hres a heq
      exact ⟨c, (Valuation.isEquiv_iff_val_lt_one.mp hequiv).mp hc⟩
  obtain ⟨n₀, hn₀⟩ := T3RankOneDim.hrWith_fieldFn_of_temkinOver_rankOne hT hKK hm hkS hresS hFfg hxF hx0
    hfree (hmemF t) hind hsep htor hd
  have hroot : ∀ j : ℕ, ∀ i, ((iterateFrobeniusEquiv Ω p j).symm (x i)) ^ p ^ j = x i :=
    fun j i => by rw [← T3FrobeniusLink.frobeniusEquiv_apply, RingEquiv.apply_symm_apply]
  have hEn : ∀ j, fieldEn p F x j = (towerField p z j).map φ :=
    fun j => fieldEn_eq_map_towerField φ hF z j
  obtain ⟨y, T', -, hE⟩ := hn₀ n₀ le_rfl _ (hroot n₀)
  rw [hEn] at hE
  have hFv := exists_valuation_ne_of_hasFreeValues hm hxF hx0 hfree
  have hdj : ∀ j, pDegree ((towerField p z j).map φ).topologicalClosure p = p ^ (m + 1) := by
    intro j
    rw [← hEn, ← map_fieldFn F j (hroot j), topologicalClosure_map_iterateFrobenius, pDegree_map,
      pDegree_closure_fieldFn hFv hxF j (hroot j), hd]
  have hkφ : k ≤ φ.fieldRange := fun c hc => by
    rw [← hF]
    exact F.algebraMap_mem ⟨c, hc⟩
  have hzv : Valued.v (φ (z ⟨0, hm⟩)) ≠ 0 ∧ Valued.v (φ (z ⟨0, hm⟩)) ≠ 1 :=
    ⟨(Valuation.ne_zero_iff _).2 (hx0 _), fun h =>
      valuation_ne_one_of_hasFreeValues hm hfree (hequiv.eq_one_iff_eq_one.1 h)⟩
  set ζ : Fin (m + 1) → Ω := Fin.cons (T' ^ p ^ n₀) fun i => y i ^ p ^ n₀ with hζdef
  set E := (towerField p z n₀).map φ with hEdef
  have hrange : Set.range ζ = insert (T' ^ p ^ n₀) (Set.range fun i => y i ^ p ^ n₀) :=
    Fin.range_cons _ _
  have hEle : ∀ a ∈ E, a ∈ henselization (Valued.v : Valuation Ω ℝ≥0).valuationSubring.valuation
      (adjoin k (Set.range ζ)) := fun a ha => by
    rw [hrange]
    exact hE.le_henselization a ha
  refine exists_isDenseCoordinates_descent hUP hm hk hres hrank φ hkφ hgen hK hzv hdj n₀
    (ζ := ζ) ⟨fun i => E.le_topologicalClosure ?_, ?_, fun i => ?_, fun a ha => ?_, ?_⟩
  · refine Fin.cases ?_ (fun i => ?_) i
    · simpa [hζdef] using hE.mem_t
    · simpa [hζdef] using hE.mem_y i
  · refine T3BaseChangeHR.algebraicIndependent_of_isAlgebraic (κ := Fin.cons (φ t) x)
      (algebraicIndependent_pairFamily_iff.1 hind) le_rfl fun j => ?_
    have hpow : (Fin.cons (φ t) x : Fin (m + 1) → Ω) j ^ p ^ n₀ ∈ E := by
      refine Fin.cases ?_ (fun i => ?_) j
      · rw [Fin.cons_zero, ← map_pow]
        exact Subfield.mem_map.2 ⟨_, powField_le_towerField _ (pow_mem_powField _ t), rfl⟩
      · rw [Fin.cons_succ]
        exact pow_mem (Subfield.mem_map.2 ⟨_, mem_towerField _ i, rfl⟩) _
    exact IsAlgebraic.of_pow (pow_pos hp.out.pos _)
      (isSeparable_of_mem_henselization (hEle _ hpow)).isIntegral.isAlgebraic
  · simpa [hζdef] using hE.ne_zero i
  · apply hE.hasFreeValues a
    apply hequiv.eq_one_iff_eq_one.1
    simpa [laurentMonomial, map_prod, map_zpow₀, hζdef] using ha
  · refine Subfield.topologicalClosure_minimal _ (fun a ha => ?_)
      (Subfield.isClosed_topologicalClosure _)
    have h1 := hEle a ha
    rw [T3FiniteExtensionHR.henselization_valuationSubring] at h1
    have hy0 : ζ (Fin.succ ⟨0, hm⟩) = y ⟨0, hm⟩ ^ p ^ n₀ := by rw [hζdef, Fin.cons_succ]
    have hLv : ∃ b ∈ adjoin k (Set.range ζ), Valued.v b ≠ 0 ∧ Valued.v b ≠ 1 :=
      ⟨ζ (Fin.succ ⟨0, hm⟩), subset_adjoin _ _ (Set.mem_range_self _), by
        rw [hy0]
        exact (Valuation.ne_zero_iff _).2 (hE.ne_zero _), fun h => by
        rw [hy0] at h
        exact valuation_ne_one_of_hasFreeValues hm hE.hasFreeValues
          (hequiv.eq_one_iff_eq_one.1 h)⟩
    exact henselization_le_closureField hLv h1

/-- **Theorem 7.4.27, part 4, in a complete field** (Volume 9 of the handbook, which is Theorem 6.11.10, part 4, with Theorem 7.4.19). Assume the corrected theorem of Temkin (`TemkinSplitDiscOver`), the theorem of Knaf and Kuhlmann and (UP`_m`) with `m > 0`. Let the values of `k` be `1`, let `k` be the residue field of `Ω`, and let no `m + 1` nonzero elements of `Ω` have free values. Let `φ : K → Ω` be a map of fields, and let its image `F` contain `k` and be finitely generated over `k`, with `[F̂ : F̂^p] = p ^ (m + 1)`. Let `(z, t)` with `z ∈ K ^ m` generate `K` over `K^p`, with `[K : K^p] = p ^ (m + 1)`, nonzero `z_i`, free values of `φ (z_i)` and the conditions of Theorem 7.4.19 on `(φ (z), φ (t))`. Then the closure of `F` has a rational coordinate system.

Theorem 7.4.19 gives HR(`E_n`) for some `n`, so the closure of `φ (E_n)` has a rational coordinate system. `exists_isDenseCoordinates_descent` carries it down to `E_0 = K`. -/
theorem exists_isDenseCoordinates_of_temkin (hT : TemkinSplitDiscOver.{u} p)
    (hKK : KnafKuhlmannTrivialBase.{u}) (hUP : StepByPthRootProblem.{u} p m) (hm : 0 < m)
    (hk : ∀ c : k, c ≠ 0 → Valued.v (c : Ω) = 1)
    (hres : ∀ a : Ω, Valued.v a = 1 → ∃ c : k, Valued.v (a - c) < 1)
    (hrank : ∀ e : Fin (m + 1) → Ω, (∀ i, e i ≠ 0) →
      ∃ a : Fin (m + 1) → ℤ, a ≠ 0 ∧ ∏ i, Valued.v (e i) ^ a i = 1)
    (φ : K →+* Ω) {F : IntermediateField k Ω} (hF : F.toSubfield = φ.fieldRange) (hFfg : F.FG)
    {z : Fin m → K} {t : K}
    (hgen : Subfield.closure ((pthPowers K p : Set K) ∪ insert t (Set.range z)) = ⊤)
    (hK : pDegree K p = p ^ (m + 1)) (hz0 : ∀ i, z i ≠ 0)
    (hfree : HasFreeValues (Valued.v : Valuation Ω ℝ≥0).valuationSubring fun i => φ (z i))
    (hind : AlgebraicIndependent k (pairFamily (fun i => φ (z i)) (φ t)))
    (hsep : ∀ a ∈ F, IsSeparable (adjoin k (insert (φ t) (Set.range fun i => φ (z i)))) a)
    (htor : ∀ a ∈ F, a ≠ 0 → ∃ N : ℕ, 0 < N ∧ ∃ b ∈ genField k (fun i => φ (z i)),
      (Valued.v : Valuation Ω ℝ≥0).valuationSubring.valuation (a ^ N) =
        (Valued.v : Valuation Ω ℝ≥0).valuationSubring.valuation b)
    (hd : pDegree F.toSubfield.topologicalClosure p = p ^ (m + 1)) :
    ∃ ζ : Fin (m + 1) → Ω, IsDenseCoordinates k φ.fieldRange.topologicalClosure ζ :=
  exists_isDenseCoordinates_of_temkin_rankOne hT hKK.rankOne hUP hm hk hres hrank φ hF hFfg hgen hK hz0
    hfree hind hsep htor hd

end Complete

/-! ### HR(`K`) in the case `d = r + 1` -/

section HR

open T3HRSmall

variable {p r : ℕ} [hp : Fact p.Prime] {k K Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p]
  [Field K] [Algebra k K] [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]
  [Algebra k Ω] [IsScalarTower k K Ω] {V : ValuationSubring K} [Algebra k V]
  [IsScalarTower k V K] {W : ValuationSubring Ω}

/-- **HR in the case `d = r + 1`, from the form in rank one of the theorem of Knaf and Kuhlmann** (Volume 9, Theorem 7.4.27, part 4, of the handbook, which is Theorem 6.11.10, part 4, with Theorem 7.4.19 and Lemma 7.2.3). This is `hasRationalHenselianSubfield_of_isAnalyticCompletion` with `KnafKuhlmannTrivialBaseRankOne` in place of `KnafKuhlmannTrivialBase`. The proof uses the theorem of Knaf and Kuhlmann only at a valuation with values in `ℝ≥0`. -/
theorem hasRationalHenselianSubfield_of_isAnalyticCompletion_rankOne (hT : TemkinSplitDiscOver.{u} p)
    (hKK : KnafKuhlmannTrivialBaseRankOne.{u}) (hUP : StepByPthRootProblem.{u} p r) (hr : 0 < r)
    (hS : IsT2Setting r k K Ω V W) (hL : IsAnalyticCompletion p r V) :
    HasRationalHenselianSubfield r k K V W := by
  classical
  have hD := hS.data
  -- Step 1: a valuation `w` of `Ω` with values in `ℝ≥0` and the order of `W`.
  have : MulArchimedean W.ValueGroup :=
    T3HRSmall.mulArchimedean_of_comap_eq hS.comap_eq hD.ringKrullDim_eq
  have : W.valuation.IsNontrivial :=
    T3HRSmall.isNontrivial_of_comap_eq hS.comap_eq hD.ringKrullDim_eq
  obtain ⟨wΩ, hwΩ⟩ := exists_valuation_nnreal W.valuation
  set wK : Valuation K ℝ≥0 := wΩ.comap (algebraMap K Ω) with hwK
  have hwKV : ∀ a b : K, wK a < wK b ↔ V.valuation a < V.valuation b := fun a b => by
    rw [Valuation.comap_apply, Valuation.comap_apply, hwΩ,
      valuation_lt_iff_of_comap_eq hS.comap_eq]
  let : Valued K ℝ≥0 := Valued.mk' wK
  let : Valued Ω ℝ≥0 := Valued.mk' wΩ
  obtain ⟨a₀, ha₀, ha₀1⟩ := T3RationalDense.exists_valuation_lt_one hD.ringKrullDim_eq
  have hwa₀ : wK a₀ < 1 := by
    have h := (hwKV a₀ 1).2 (by rwa [map_one])
    rwa [map_one] at h
  have : (Valued.v : Valuation K ℝ≥0).IsNontrivial := ⟨⟨a₀, (map_ne_zero wK).2 ha₀, hwa₀.ne⟩⟩
  have : (Valued.v : Valuation Ω ℝ≥0).IsNontrivial :=
    ⟨⟨algebraMap K Ω a₀, (map_ne_zero wK).2 ha₀, hwa₀.ne⟩⟩
  have hkK : ∀ c : k, c ≠ 0 → wK (algebraMap k K c) = 1 := fun c hc => by
    have h := (eq_iff_of_lt_iff hwKV (algebraMap k K c) 1).2
      (by rw [valuation_algebraMap_eq_one hc, map_one])
    rwa [map_one] at h
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have : Algebra.EssFiniteType k K := IntermediateField.fg_top_iff.mp hD.isFunctionField
  have hm : IsAnalyticRegime K p r := T3RationalDense.finrank_pthPowers (k := k) hD.trdeg
  -- Step 2: the complete field `Ω'` and the map `φ : K → Ω'`.
  have : IsAlgClosed (UniformSpace.Completion Ω) :=
    T3CompletionAlgClosed.completionIsAlgClosed_holds Ω inferInstance
  have : UniformContinuousConstSMul K Ω := ⟨fun c => by
    have h : (fun y : Ω => c • y) = fun y : Ω => algebraMap K Ω c • y :=
      funext fun y => (Algebra.smul_def c y).trans (smul_eq_mul _ _).symm
    rw [h]
    exact uniformContinuous_const_smul _⟩
  have : UniformContinuousConstSMul k Ω := ⟨fun c => by
    have h : (fun y : Ω => c • y) = fun y : Ω => algebraMap k Ω c • y :=
      funext fun y => (Algebra.smul_def c y).trans (smul_eq_mul _ _).symm
    rw [h]
    exact uniformContinuous_const_smul _⟩
  set φ : K →+* UniformSpace.Completion Ω := algebraMap K (UniformSpace.Completion Ω) with hφ
  have hv : ∀ y : K, Valued.v (φ y) = Valued.v y :=
    fun y => Valued.valuedCompletion_apply (algebraMap K Ω y)
  have : (Valued.v : Valuation (UniformSpace.Completion Ω) ℝ≥0).IsNontrivial :=
    ⟨⟨φ a₀, by rw [hv]; exact (map_ne_zero wK).2 ha₀, by rw [hv]; exact hwa₀.ne⟩⟩
  have : CharP (UniformSpace.Completion Ω) p := charP_of_injective_algebraMap φ.injective p
  have hφk : algebraMap k (UniformSpace.Completion Ω) = φ.comp (algebraMap k K) :=
    IsScalarTower.algebraMap_eq k K _
  set k' : Subfield (UniformSpace.Completion Ω) := (φ.comp (algebraMap k K)).fieldRange
    with hk'def
  have : IsAlgClosed k' := IsAlgClosed.of_ringEquiv k k' (φ.comp (algebraMap k K)).rangeRestrictFieldEquiv
  have hk'φ : k' ≤ φ.fieldRange := fun c hc => by
    obtain ⟨d, rfl⟩ := RingHom.mem_fieldRange.1 hc
    exact RingHom.mem_fieldRange.2 ⟨algebraMap k K d, rfl⟩
  have hrangek : Set.range (algebraMap k (UniformSpace.Completion Ω)) =
      Set.range (algebraMap k' (UniformSpace.Completion Ω)) := by
    rw [hφk]
    ext a
    constructor
    · rintro ⟨d, rfl⟩
      exact ⟨⟨_, RingHom.mem_fieldRange.2 ⟨d, rfl⟩⟩, rfl⟩
    · rintro ⟨⟨_, hc⟩, rfl⟩
      obtain ⟨d, rfl⟩ := RingHom.mem_fieldRange.1 hc
      exact ⟨d, rfl⟩
  have hcoe : ∀ T : Set (UniformSpace.Completion Ω),
      ((adjoin k T : IntermediateField k (UniformSpace.Completion Ω)) :
        Set (UniformSpace.Completion Ω)) = (adjoin k' T : Set (UniformSpace.Completion Ω)) := by
    intro T
    change ((adjoin k T).toSubfield : Set (UniformSpace.Completion Ω)) = (adjoin k' T).toSubfield
    rw [adjoin_toSubfield, adjoin_toSubfield, hrangek]
  set F : IntermediateField k' (UniformSpace.Completion Ω) :=
    φ.fieldRange.toIntermediateField fun c => hk'φ c.2 with hFdef
  have hF : F.toSubfield = φ.fieldRange := rfl
  have hFfg : F.FG := by
    obtain ⟨S, hS'⟩ := hD.isFunctionField
    have h1 : (adjoin k (S : Set K)).toSubfield.map φ = φ.fieldRange := by
      rw [hS', IntermediateField.top_toSubfield, ← RingHom.fieldRange_eq_map]
    refine ⟨S.image φ, IntermediateField.toSubfield_injective ?_⟩
    rw [hF, ← h1, adjoin_toSubfield, adjoin_toSubfield, RingHom.map_field_closure, Set.image_union,
      Finset.coe_image]
    refine congrArg Subfield.closure (congrArg (· ∪ φ '' (S : Set K)) ?_)
    ext a
    constructor
    · rintro ⟨⟨_, hc⟩, rfl⟩
      obtain ⟨d, rfl⟩ := RingHom.mem_fieldRange.1 hc
      exact ⟨algebraMap k K d, ⟨d, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨d, rfl⟩, rfl⟩
      exact ⟨⟨_, RingHom.mem_fieldRange.2 ⟨d, rfl⟩⟩, rfl⟩
  -- Step 3: the admissible family `(z, t)` of Proposition 7.4.23, part 2.
  obtain ⟨z, t, hz0, hzfree, -, hpb⟩ :=
    exists_isAdmissibleWith (V := V) (p := p) (hm : pDegree K p = p ^ (r + 1)) hD.rationalRank_eq
  have hgen := closure_pthPowers_union_eq_top_of_isPBasis hpb
  have hpbk : IsPBasis k p (insert t (Finset.univ.image z)) := by
    have key : ∀ S T : Subring K, S = T →
        (LinearIndependent S (pMonomial (p := p) (insert t (Finset.univ.image z))) ∧
          ⊤ ≤ Submodule.span S (Set.range (pMonomial (p := p) (insert t (Finset.univ.image z))))) →
        (LinearIndependent T (pMonomial (p := p) (insert t (Finset.univ.image z))) ∧
          ⊤ ≤ Submodule.span T
            (Set.range (pMonomial (p := p) (insert t (Finset.univ.image z))))) := by
      rintro S T rfl h
      exact h
    exact key _ _ (pSubring_eq_pSubring_bot (k := k)).symm hpb
  have : Algebra.IsSeparable (adjoin k ((insert t (Finset.univ.image z) : Finset K) : Set K)) K :=
    T1PBasisExists.isSeparable_adjoin_of_isPBasis hpbk
  have hBset : ((insert t (Finset.univ.image z) : Finset K) : Set K) = insert t (Set.range z) := by
    rw [Finset.coe_insert, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  have hindK : AlgebraicIndependent k (pairFamily z t) :=
    T3FrobeniusLink.algebraicIndependent_of_isAlgebraic (by rw [hD.trdeg]; push_cast; rfl)
      fun a => by
        rw [range_pairFamily, ← hBset]
        exact (Algebra.IsSeparable.isSeparable _ a).isIntegral.isAlgebraic
  -- Step 4: the hypotheses of Theorem 7.4.19 in `Ω'`.
  have hequivS : (Valued.v : Valuation (UniformSpace.Completion Ω) ℝ≥0).IsEquiv
      (Valued.v : Valuation (UniformSpace.Completion Ω) ℝ≥0).valuationSubring.valuation :=
    Valuation.isEquiv_valuation_valuationSubring _
  have hpair : pairFamily (fun i => φ (z i)) (φ t) = φ ∘ pairFamily z t :=
    funext fun o => by cases o <;> rfl
  have hind : AlgebraicIndependent k' (pairFamily (fun i => φ (z i)) (φ t)) := by
    rw [hpair]
    exact (algebraicIndependent_ringHom_iff_of_comp_eq
      (φ.comp (algebraMap k K)).rangeRestrictFieldEquiv φ φ.injective
      (RingHom.ext fun _ => rfl)).2 hindK
  have hsep : ∀ a ∈ F, IsSeparable (adjoin k' (insert (φ t) (Set.range fun i => φ (z i)))) a := by
    intro a ha
    obtain ⟨y, rfl⟩ := RingHom.mem_fieldRange.1 ha
    have h1 := T3RationalDense.isSeparable_map (Ω := UniformSpace.Completion Ω)
      (adjoin k ((insert t (Finset.univ.image z) : Finset K) : Set K)) y
    refine isSeparable_of_range_subset ?_ h1
    rintro _ ⟨⟨c, hc⟩, rfl⟩
    refine ⟨⟨c, ?_⟩, rfl⟩
    rw [IntermediateField.adjoin_map, hBset, Set.image_insert_eq, ← Set.range_comp] at hc
    rw [← SetLike.mem_coe, ← hcoe]
    exact hc
  have htor : ∀ a ∈ F, a ≠ 0 → ∃ N : ℕ, 0 < N ∧ ∃ b ∈ genField k' (fun i => φ (z i)),
      (Valued.v : Valuation (UniformSpace.Completion Ω) ℝ≥0).valuationSubring.valuation (a ^ N) =
        (Valued.v : Valuation (UniformSpace.Completion Ω) ℝ≥0).valuationSubring.valuation b := by
    intro a ha ha0
    obtain ⟨y, rfl⟩ := RingHom.mem_fieldRange.1 ha
    have hy0 : y ≠ 0 := fun h => ha0 (by rw [h, map_zero])
    obtain ⟨n, hn, e, he⟩ := T3RationalDense.exists_pow_valuation_eq hD hz0 hzfree hy0
    refine ⟨n, hn, φ (laurentMonomial z e), ?_, ?_⟩
    · have hmem : ∀ i, φ (z i) ∈ genField k' (fun i => φ (z i)) :=
        fun i => Subfield.subset_closure (Or.inr ⟨i, rfl⟩)
      rw [map_laurentMonomial, laurentMonomial]
      exact prod_mem fun i _ => zpow_mem (hmem i) (e i)
    · apply hequivS.eq_iff.1
      rw [← map_pow, hv, hv]
      exact (eq_iff_of_lt_iff hwKV _ _).2 he
  have hdC : pDegree φ.fieldRange.topologicalClosure p = p ^ (r + 1) :=
    T3CompletionRegime.pDegree_closure_of_isAnalyticCompletion φ hv hwKV hL
  have hfree : HasFreeValues (Valued.v : Valuation (UniformSpace.Completion Ω) ℝ≥0).valuationSubring
      fun i => φ (z i) := by
    intro a ha
    apply hzfree a
    have h1 : Valued.v (φ (laurentMonomial z a)) = 1 := by
      rw [map_laurentMonomial]
      exact hequivS.eq_one_iff_eq_one.2 ha
    rw [hv] at h1
    have h2 := (eq_iff_of_lt_iff hwKV (laurentMonomial z a) 1).1 (by rw [map_one]; exact h1)
    rwa [map_one] at h2
  -- Step 5: the field `k'` is trivially valued and it is the residue field of `Ω'`.
  have hk' : ∀ c : k', c ≠ 0 → Valued.v (c : UniformSpace.Completion Ω) = 1 := by
    rintro ⟨_, hc⟩ hc0
    obtain ⟨d, rfl⟩ := RingHom.mem_fieldRange.1 hc
    have hd0 : d ≠ 0 := by
      rintro rfl
      exact hc0 (Subtype.ext (by simp))
    change Valued.v (φ (algebraMap k K d)) = 1
    rw [hv]
    exact hkK d hd0
  have hres : ResidueSurjective wΩ ((algebraMap K Ω).comp (algebraMap k K)) :=
    ResidueSurjective.of_isAlgebraic (v := wK) (w := wΩ) (fun _ => rfl) hkK
      ((residueSurjective_of_isT2Data hD).of_isEquiv
        (fun a b => (le_iff_of_lt_iff hwKV a b).symm))
  have hres' : ∀ a : UniformSpace.Completion Ω, Valued.v a = 1 →
      ∃ c : k', Valued.v (a - c) < 1 := by
    intro y hy
    obtain ⟨z₁, hz₁, hzy⟩ := exists_coe_valuation_eq hy zero_lt_one
    obtain ⟨c, hc⟩ := hres z₁ hzy.le
    refine ⟨⟨φ (algebraMap k K c), RingHom.mem_fieldRange.2 ⟨c, rfl⟩⟩, ?_⟩
    have h2 : Valued.v ((z₁ : UniformSpace.Completion Ω) - φ (algebraMap k K c)) < 1 := by
      change Valued.v ((z₁ : UniformSpace.Completion Ω) -
        ((algebraMap K Ω (algebraMap k K c) : Ω) : UniformSpace.Completion Ω)) < 1
      rw [← UniformSpace.Completion.coe_sub, Valued.valuedCompletion_apply]
      exact hc
    have hsplit : y - φ (algebraMap k K c) =
        (y - z₁) + ((z₁ : UniformSpace.Completion Ω) - φ (algebraMap k K c)) := by ring
    change Valued.v (y - φ (algebraMap k K c)) < 1
    rw [hsplit]
    exact Valuation.map_add_lt _ hz₁ h2
  -- Step 6: the rational rank of `Ω'` is `r`.
  have hΩval : ∀ y : UniformSpace.Completion Ω, y ≠ 0 →
      ∃ n : ℕ, 0 < n ∧ ∃ z : K, Valued.v y ^ n = Valued.v z := by
    intro y hy
    obtain ⟨z, -, hzy⟩ := exists_coe_valuation_eq (y := y) rfl
      (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hy))
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [map_zero] at hzy
      exact ((Valuation.ne_zero_iff _).2 hy) hzy.symm
    obtain ⟨n, hn, c, hc⟩ :=
      exists_pow_valuation_eq_algebraMap (w := wΩ) hz0 (Algebra.IsAlgebraic.isAlgebraic (R := K) z)
    refine ⟨n, hn, c, ?_⟩
    rw [← hzy, ← map_pow]
    exact hc
  have hrank : ∀ e : Fin (r + 1) → UniformSpace.Completion Ω, (∀ i, e i ≠ 0) →
      ∃ a : Fin (r + 1) → ℤ, a ≠ 0 ∧ ∏ i, Valued.v (e i) ^ a i = 1 := by
    intro e he
    choose n hn z' hz' using fun i => hΩval (e i) (he i)
    have hz'0 : ∀ i, z' i ≠ 0 := fun i h => by
      have h' := hz' i
      rw [h, map_zero] at h'
      exact pow_ne_zero _ ((Valuation.ne_zero_iff _).2 (he i)) h'
    have hnf := not_hasFreeValues_succ hD.rationalRank_eq z' hz'0
    simp only [HasFreeValues, not_forall] at hnf
    obtain ⟨a, ha1, ha0⟩ := hnf
    refine ⟨fun i => (n i : ℤ) * a i, fun h => ha0 (funext fun i => ?_), ?_⟩
    · have h' := congrFun h i
      simp only [Pi.zero_apply, mul_eq_zero, Nat.cast_eq_zero] at h'
      rcases h' with h' | h'
      · exact absurd h' (hn i).ne'
      · exact h'
    · have h1 : (Valued.v : Valuation K ℝ≥0) (laurentMonomial z' a) = 1 := by
        have h' := (eq_iff_of_lt_iff hwKV (laurentMonomial z' a) 1).2 (by rw [ha1, map_one])
        rwa [map_one] at h'
      rw [← h1, laurentMonomial, map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [map_zpow₀, zpow_mul, zpow_natCast, hz' i]
  -- Step 7: Theorem 7.4.27, part 4, in `Ω'`.
  obtain ⟨ζ, hζ⟩ := exists_isDenseCoordinates_of_temkin_rankOne hT hKK hUP hr hk' hres' hrank φ hF
    hFfg hgen hm hz0 hfree hind hsep htor hdC
  -- Step 8: the closure `C` of `K` in `Ω'` and Corollary 7.4.7.
  set C := φ.fieldRange.topologicalClosure with hCdef
  have hφC : ∀ y, φ y ∈ C := fun y =>
    Subfield.le_topologicalClosure _ (RingHom.mem_fieldRange.2 ⟨y, rfl⟩)
  let : Algebra K C := (φ.codRestrict C hφC).toAlgebra
  let : Algebra k C := ((algebraMap K C).comp (algebraMap k K)).toAlgebra
  have : IsScalarTower k K C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k C (UniformSpace.Completion Ω) :=
    IsScalarTower.of_algebraMap_eq fun c => RingHom.congr_fun hφk c
  set f : C →ₐ[k] UniformSpace.Completion Ω := IsScalarTower.toAlgHom k C _ with hfdef
  set w : Valuation C ℝ≥0 :=
    (Valued.v : Valuation (UniformSpace.Completion Ω) ℝ≥0).comap C.subtype with hw
  have hadj : ∀ η : Fin (r + 1) → C,
      (adjoin k (Set.range η)).map f = adjoin k (Set.range fun i => (η i : UniformSpace.Completion Ω)) :=
    fun η => by
      rw [IntermediateField.adjoin_map, ← Set.range_comp]
      rfl
  have hequiv : (w.comap (algebraMap K C)).IsEquiv V.valuation := fun a b => by
    change Valued.v (φ a) ≤ Valued.v (φ b) ↔ _
    rw [hv, hv]
    exact le_iff_of_lt_iff hwKV a b
  have hcomp : IsSequentiallyComplete w := by
    intro a ha
    obtain ⟨x, hx⟩ := T3CompletionEmbedding.isSequentiallyComplete_of_completeSpace
      (fun n => (a n : UniformSpace.Completion Ω)) ha
    have hxC : x ∈ C := by
      rw [← SetLike.mem_coe, ← (Subfield.isClosed_topologicalClosure _).closure_eq,
        mem_closure_iff_valuation]
      intro ε hε
      obtain ⟨N, hN⟩ := hx ε hε
      exact ⟨a N, (a N).2, by rw [Valuation.map_sub_swap]; exact hN N le_rfl⟩
    exact ⟨⟨x, hxC⟩, hx⟩
  have hK : DenseSubfield w (algebraMap K C).fieldRange := by
    intro x y hy
    have hy0 : (y : UniformSpace.Completion Ω) ≠ 0 := fun h => hy (Subtype.ext h)
    have hx := x.2
    rw [← SetLike.mem_coe, coe_topologicalClosure, mem_closure_iff_valuation] at hx
    obtain ⟨c, hc, hlt⟩ := hx (Valued.v (y : UniformSpace.Completion Ω))
      (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hy0))
    obtain ⟨b, rfl⟩ := RingHom.mem_fieldRange.1 hc
    exact ⟨algebraMap K C b, RingHom.mem_fieldRange.2 ⟨b, rfl⟩, hlt⟩
  refine T3RationalDense.hasRationalHenselianSubfield_of_dense_completion (L := C) (w := w) hS
    hequiv hcomp hK hdC (fun i => ⟨ζ i, hζ.mem i⟩)
    (fun i => ((Valuation.ne_zero_iff Valued.v).2 (hζ.ne_zero i) :
      Valued.v (ζ i.succ) ≠ 0)) hζ.free ?_
  intro x y hy
  have hy0 : (y : UniformSpace.Completion Ω) ≠ 0 := fun h => hy (Subtype.ext h)
  have hx := hζ.le_closure x.2
  rw [← SetLike.mem_coe, coe_topologicalClosure, mem_closure_iff_valuation] at hx
  obtain ⟨d, hd, hlt⟩ := hx (Valued.v (y : UniformSpace.Completion Ω))
    (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hy0))
  have hd' : d ∈ (adjoin k (Set.range fun i => ((⟨ζ i, hζ.mem i⟩ : C) : UniformSpace.Completion Ω)) :
      IntermediateField k (UniformSpace.Completion Ω)) := by
    rw [← SetLike.mem_coe, hcoe]
    exact hd
  rw [← hadj] at hd'
  obtain ⟨d', hd'', rfl⟩ := hd'
  exact ⟨d', hd'', hlt⟩

/-- **HR in the case `d = r + 1`** (Volume 9, Theorem 7.4.27, part 4, of the handbook, which is Theorem 6.11.10, part 4, with Theorem 7.4.19 and Lemma 7.2.3). Assume the corrected theorem of Temkin (`TemkinSplitDiscOver`), the theorem of Knaf and Kuhlmann and (UP`_r`) with `r > 0`. In the setting of Target T3, let the `p`-degree of the completion of `K` be `p ^ (r + 1)`. Then HR(`K`) holds. The proof is in the module docstring. -/
theorem hasRationalHenselianSubfield_of_isAnalyticCompletion (hT : TemkinSplitDiscOver.{u} p)
    (hKK : KnafKuhlmannTrivialBase.{u}) (hUP : StepByPthRootProblem.{u} p r) (hr : 0 < r)
    (hS : IsT2Setting r k K Ω V W) (hL : IsAnalyticCompletion p r V) :
    HasRationalHenselianSubfield r k K V W :=
  hasRationalHenselianSubfield_of_isAnalyticCompletion_rankOne hT hKK.rankOne hUP hr hS hL

end HR

/-! ### The named statement `HRLargeOfStep` -/

/-- **The named statement `HRLargeOfStep`** (Volume 9, Theorem 7.4.27, part 4, of the handbook, which is Theorem 6.11.10, part 4, with Theorem 7.4.19). The corrected theorem of Temkin (`TemkinSplitDiscOver p`) and the theorem of Knaf and Kuhlmann (`KnafKuhlmannTrivialBase`) give `Singularity.T3Assembly.HRLargeOfStep p r`: (UP`_r`) gives HR(`K`) for each field of the wild case with `d = r + 1`. The wild condition gives that `p` is a prime (`Singularity.T3Assembly.prime_of_wild`) and that `r > 0`. -/
theorem hrLargeOfStep_of_temkinOver {p r : ℕ} (hT : TemkinSplitDiscOver.{u} p)
    (hKK : KnafKuhlmannTrivialBase.{u}) : HRLargeOfStep.{u} p r := by
  intro hUP k K Ω _ _ _ _ _ _ _ _ _ _ _ V _ _ W hS hwild hL
  have : Fact p.Prime := ⟨prime_of_wild k V hS.data.rationalRank_eq hwild⟩
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact (hwild ⟨Fin.elim0, fun c h _ i => i.elim0⟩).elim
  · exact hasRationalHenselianSubfield_of_isAnalyticCompletion hT hKK hUP hr hS hL

/-- **The named statement `HRLargeOfStep` from the form in rank one of the theorem of Knaf and Kuhlmann** (Volume 9, Theorem 7.4.27, part 4, of the handbook, with Theorem 7.4.19). This is `hrLargeOfStep_of_temkinOver` with `KnafKuhlmannTrivialBaseRankOne` in place of `KnafKuhlmannTrivialBase`. The theorem `Singularity.T3RankOneDefectless.hrLargeOfStep_of_temkinOver_holds` removes this hypothesis. -/
theorem hrLargeOfStep_of_temkinOver_rankOne {p r : ℕ} (hT : TemkinSplitDiscOver.{u} p)
    (hKK : KnafKuhlmannTrivialBaseRankOne.{u}) : HRLargeOfStep.{u} p r := by
  intro hUP k K Ω _ _ _ _ _ _ _ _ _ _ _ V _ _ W hS hwild hL
  have : Fact p.Prime := ⟨prime_of_wild k V hS.data.rationalRank_eq hwild⟩
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact (hwild ⟨Fin.elim0, fun c h _ i => i.elim0⟩).elim
  · exact hasRationalHenselianSubfield_of_isAnalyticCompletion_rankOne hT hKK hUP hr hS hL

/-- **The named statement `HRLargeOfStep` in the form of box B7c** (Volume 9, Theorem 7.4.27, part 4, of the handbook). The statement `TemkinSplitDisc p` and the theorem of Knaf and Kuhlmann give `Singularity.T3Assembly.HRLargeOfStep p r`. `T3QuotedInputs.temkinSplitDiscOver_of_temkinSplitDisc` gives the corrected statement `TemkinSplitDiscOver p`. The statement `TemkinSplitDisc` is false as stated, so use `hrLargeOfStep_of_temkinOver`. -/
theorem hrLargeOfStep_holds {p r : ℕ} (hT : TemkinSplitDisc.{u} p)
    (hKK : KnafKuhlmannTrivialBase.{u}) : HRLargeOfStep.{u} p r :=
  hrLargeOfStep_of_temkinOver (temkinSplitDiscOver_of_temkinSplitDisc hT) hKK

/-- **`HRLargeOfStep` from `AbhyankarDefectless`** (Volume 9, Theorem 7.4.27, part 4, of the handbook, with Theorem 7.4.14 and Corollary 5.12.4, part 1). The corrected theorem of Temkin (`TemkinSplitDiscOver p`) and the named hypothesis `AbhyankarDefectless` give `Singularity.T3Assembly.HRLargeOfStep p r`. `T3KnafKuhlmannFromStability.knafKuhlmannTrivialBase_of_abhyankarDefectless` gives the theorem of Knaf and Kuhlmann. -/
theorem hrLargeOfStep_of_abhyankarDefectless {p r : ℕ} (hT : TemkinSplitDiscOver.{u} p)
    (hAD : AbhyankarDefectless.{u}) : HRLargeOfStep.{u} p r :=
  hrLargeOfStep_of_temkinOver hT
    (T3KnafKuhlmannFromStability.knafKuhlmannTrivialBase_of_abhyankarDefectless hAD)

end T3HRLargeProof

end Singularity
