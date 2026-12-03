/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.TranscendenceDefectTwo
import Singularity.Valuation.T1PBasisExists
import Singularity.Valuation.T1CompleteCase
import Singularity.Valuation.T1HenselizationDense
import Singularity.Valuation.Uniformization.MonomialGroundField

/-!
# The choice of the p-basis for Target T4

This file is a step to Target T4 of the milestone S12 (issue #676), the complete case over the first level (Volume 9, Theorem 3.57.5 and Corollary 3.57.6 of the handbook). It proves the steps of the proof of Theorem 3.57.5 that choose the element `z` and the `p`-basis `y = (x, z, s₂, ..., s_s)` of `F`. These are the boxes D1 to D4 and E6 of issue #676. The file `Singularity/Valuation/T4Assembly.lean` uses them.

Let `k` be an algebraically closed field of characteristic `p > 0`, let `F` be a function field over `k` with `trdeg_k F = m + s` and `s ≥ 1`, and let `V` be a valuation of `F/k` of rank one. Let `(x, t₁)` be the data of Target T4 (`Singularity.IsCompleteOverFirstLevel`): the values of `x` are linearly independent, `k(x, t₁)` is immediate over `K₀ = k(x)`, and `k(x, t₁)` is dense in `F`.

## The proof

1. **The values and the residues of `K₀`** (box D1, Volume 9, Lemma 3.55.2 of the handbook). Each nonzero `c ∈ K₀` has the value of a Laurent monomial `x^a`, and each `c ∈ K₀` with `v c = 1` has `d ∈ k` with `v(c - d) < 1`. The proof uses the form `c (1 + G) = d x^a (1 + F)` of `Singularity.MonomialValuation.exists_eq_mul_one_add_of_mem`.
2. **The values and the residues of `F`** (box D1). The field `k(x, t₁)` is dense in `F` and immediate over `K₀`. So each nonzero element of `F` has the value of a Laurent monomial, each element of value `1` has a residue in `k`, and `F` is immediate over `K₀`. In particular the residue field of `V` is `k`.
3. **The family `x` is `p`-independent** (box D2, Lemma 3.57.2). The values of `x` are a basis of the value group, so `Singularity.T1PBasisExists.isPIndependent_image` applies. A `p`-basis of `F` that contains `x` has `m + s` elements, so there is `b ∈ F` with `b ∉ F^p(x)`. For each `y₀ ≠ 0` there is also such an element `w` with `v w < v y₀`: take `w = c^p b` with `c` a power of `x₁` or of `x₁⁻¹`.
4. **The choice of `z`** (box E6, Steps 4 and 5 of the proof of Theorem 3.57.5). If the distance of `t₁` from `K₀` is infinite, then `t₁` is a limit of elements of `K₀`, so `K₀` is dense in `F`, and each `z ∉ F^p(x)` gives a dense field `k(x, z)`. If the distance is finite with the witness `y₀`, take `z = t₁` if `t₁ ∉ F^p(x)`, and `z = t₁ + w` with `v w < v y₀` and `w ∉ F^p(x)` otherwise. Then `z ∉ F^p(x)` and `v(z - t₁) < v y₀`. The perturbation of Lemmas 3.57.3 and 3.57.4 (a hypothesis of the theorem) puts `t₁` in the closure of `k(x, z)`. So `k(x, t₁)` lies in the closure of `k(x, z)`, and `k(x, z)` is dense in `F`.
5. **The `p`-basis** (boxes D3 and D4, Lemma 3.57.2 and Step 3 of the proof of Theorem 3.57.5). The family `(x, z)` is `p`-independent, and it is a part of a `p`-basis `B` of `F` with `m + s` elements. The field `F` is finite and separable over `k(B)`, so `B` is a transcendence basis of `F/k`. Let `Y = B \ {x, z}`. Then `Y` is algebraically independent over `k(x, z)`, `z` is transcendental over `K₀`, and `F` is finite and separable over `k(x, z)(Y) = k(B)`.

## Main results

* `Singularity.T4PBasis.exists_value_eq_of_mem_adjoin` and `Singularity.T4PBasis.exists_sub_algebraMap_lt_one_of_mem_adjoin`: the values and the residues of `K₀`.
* `Singularity.T4PBasis.exists_value_eq` and `Singularity.T4PBasis.exists_sub_algebraMap_lt_one`: the values and the residues of `F`.
* `Singularity.T4PBasis.isImmediateOver`: each intermediate field is immediate over `K₀`.
* `Singularity.T4PBasis.algebraMap_residueField_surjective_of_forall` and `Singularity.T4PBasis.algebraMap_residueField_surjective`: the residue field of `V` is `k`.
* `Singularity.T4PBasis.denseSubfield_of_le_limits`: a field whose closure contains a dense field is dense.
* `Singularity.T4PBasis.algebraicIndependent_sdiff`: the part `B \ S` of an algebraically independent set `B` is algebraically independent over `k(S)`.
* `Singularity.T4PBasis.exists_dense_not_mem_adjoin`: the choice of `z` (box E6).
* `Singularity.T4PBasis.exists_completion_data`: the `p`-basis through `(x, z)` (boxes D3 and D4).

## What is not proved

* The file does not prove the perturbation of Lemmas 3.57.3 and 3.57.4 of the handbook. The theorem `Singularity.T4PBasis.exists_dense_not_mem_adjoin` takes it as a hypothesis. The named statement is `Singularity.T4Assembly.PerturbationInClosure`, and `Singularity.T4Perturbation.perturbationInClosure_holds` proves it.
* The file does not prove the property M or local uniformization. Target T4 is in `Singularity/Valuation/T4Assembly.lean` and `Singularity/Valuation/T4Final.lean`.

## References

* Volume 9, Section 3.57 of the handbook (Lemmas 3.57.2, 3.57.3 and 3.57.4, Theorem 3.57.5).
* Volume 9, Section 3.55 of the handbook (Lemmas 3.55.2 and 3.55.5).
* Volume 1, Section 6.2 of the handbook (`p`-bases).
-/

open IsLocalRing

namespace Singularity

namespace T4PBasis

/-! ### The values and the residues -/

section Values

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {V : ValuationSubring F}
  [Algebra k V] [IsScalarTower k V F] {m : ℕ} {x : Fin m → F}

/-- **The values of `K₀`** (Volume 9, Lemma 3.55.2 of the handbook). Let the values of `x` be linearly independent. Then each nonzero element `c` of `K₀ = k(x)` has the value of a Laurent monomial `x^a`. -/
theorem exists_value_eq_of_mem_adjoin (hx : IsValueIndependent V x) {c : F}
    (hc : c ∈ IntermediateField.adjoin k (Set.range x)) (hc0 : c ≠ 0) :
    ∃ a : Fin m → ℤ, V.valuation c = V.valuation (laurentMonomial x a) := by
  obtain ⟨d, a, F', G, hd, hF, hG, h⟩ :=
    MonomialValuation.exists_eq_mul_one_add_of_mem (k := k) (V := V) hx.1 hx.2 hc hc0
  refine ⟨a, ?_⟩
  have h2 := congrArg V.valuation h
  rwa [map_mul, map_mul, map_mul, Valuation.map_one_add_of_lt _ hF,
    Valuation.map_one_add_of_lt _ hG, mul_one, mul_one,
    MonomialValuation.valuation_algebraMap_eq_one hd, one_mul] at h2

/-- **The residues of `K₀`** (Volume 9, Lemma 3.55.2 of the handbook). Let the values of `x` be linearly independent. Then each element `c` of `K₀ = k(x)` with `v c = 1` has `d ∈ k` with `v(c - d) < 1`. -/
theorem exists_sub_algebraMap_lt_one_of_mem_adjoin (hx : IsValueIndependent V x) {c : F}
    (hc : c ∈ IntermediateField.adjoin k (Set.range x)) (hc1 : V.valuation c = 1) :
    ∃ d : k, V.valuation (c - algebraMap k F d) < 1 := by
  have hc0 : c ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hc1
    exact zero_ne_one hc1
  obtain ⟨d, a, F', G, hd, hF, hG, h⟩ :=
    MonomialValuation.exists_eq_mul_one_add_of_mem (k := k) (V := V) hx.1 hx.2 hc hc0
  have ha : a = 0 := by
    apply hx.2 a
    have h2 := congrArg V.valuation h
    rw [map_mul, map_mul, map_mul, Valuation.map_one_add_of_lt _ hF,
      Valuation.map_one_add_of_lt _ hG, mul_one, mul_one,
      MonomialValuation.valuation_algebraMap_eq_one hd, one_mul, hc1] at h2
    exact h2.symm
  rw [ha, laurentMonomial_zero, mul_one] at h
  refine ⟨d, ?_⟩
  have h3 : c - algebraMap k F d = algebraMap k F d * F' - c * G := by
    linear_combination h
  rw [h3]
  refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
  · rw [map_mul, MonomialValuation.valuation_algebraMap_eq_one hd, one_mul]
    exact hF
  · rw [map_mul, hc1, one_mul]
    exact hG

variable {t₁ : F}

/-- **The values of `F`.** In the setting of Target T4, each nonzero element `y` of `F` has the value of a Laurent monomial `x^a`. The field `k(x, t₁)` is dense in `F` and immediate over `K₀`. -/
theorem exists_value_eq (hT : IsCompleteOverFirstLevel k V x t₁) {y : F} (hy : y ≠ 0) :
    ∃ a : Fin m → ℤ, V.valuation y = V.valuation (laurentMonomial x a) := by
  obtain ⟨c, hc, -, hcy⟩ := hT.2.2.exists_valuation_sub_lt hy
  obtain ⟨c', hc', hcc'⟩ := hT.2.1.1 c hc
  have hc'0 : c' ≠ 0 := by
    rintro rfl
    rw [map_zero, hcy] at hcc'
    exact hy ((Valuation.zero_iff _).mp hcc')
  obtain ⟨a, ha⟩ := exists_value_eq_of_mem_adjoin hT.1 hc' hc'0
  exact ⟨a, by rw [← hcy, hcc', ha]⟩

/-- **The residues of `F`.** In the setting of Target T4, each element `y` of `F` with `v y = 1` has `d ∈ k` with `v(y - d) < 1`. -/
theorem exists_sub_algebraMap_lt_one (hT : IsCompleteOverFirstLevel k V x t₁) {y : F}
    (hy : V.valuation y = 1) : ∃ d : k, V.valuation (y - algebraMap k F d) < 1 := by
  obtain ⟨c, hc, hyc⟩ := hT.2.2.exists_valuation_sub_lt_one hy
  have hc1 : V.valuation c = 1 :=
    (Valuation.map_eq_of_sub_lt _ (by rw [Valuation.map_sub_swap, hy]; exact hyc)).trans hy
  obtain ⟨c', hc', hcc'⟩ := hT.2.1.2 c hc hc1
  have hc'1 : V.valuation c' = 1 :=
    (Valuation.map_eq_of_sub_lt _ (by rw [Valuation.map_sub_swap, hc1]; exact hcc')).trans hc1
  obtain ⟨d, hd⟩ := exists_sub_algebraMap_lt_one_of_mem_adjoin hT.1 hc' hc'1
  refine ⟨d, ?_⟩
  have h : y - algebraMap k F d = (y - c) + (c - c') + (c' - algebraMap k F d) := by ring
  rw [h]
  exact Valuation.map_add_lt _ (Valuation.map_add_lt _ hyc hcc') hd

/-- **Each field is immediate over `K₀`.** In the setting of Target T4, each intermediate field `L` of `F/k` is immediate over `K₀ = k(x)`, because `F` is. -/
theorem isImmediateOver (hT : IsCompleteOverFirstLevel k V x t₁) (L : IntermediateField k F) :
    IsImmediateOver V (IntermediateField.adjoin k (Set.range x)) L := by
  refine ⟨fun z _ => ?_, fun z _ hz => ?_⟩
  · by_cases hz0 : z = 0
    · exact ⟨0, zero_mem _, by rw [hz0]⟩
    · obtain ⟨a, ha⟩ := exists_value_eq hT hz0
      refine ⟨laurentMonomial x a, ?_, ha⟩
      rw [laurentMonomial]
      exact prod_mem fun i _ =>
        zpow_mem (IntermediateField.subset_adjoin k _ (Set.mem_range_self i)) _
  · obtain ⟨d, hd⟩ := exists_sub_algebraMap_lt_one hT hz
    exact ⟨algebraMap k F d, IntermediateField.algebraMap_mem _ d, hd⟩

/-- **A residue field equal to `k`.** Let each element `y` of `F` with `v y = 1` have `d ∈ k` with `v(y - d) < 1`. Then the map from `k` to the residue field of `V` is surjective. -/
theorem algebraMap_residueField_surjective_of_forall
    (h : ∀ y : F, V.valuation y = 1 → ∃ d : k, V.valuation (y - algebraMap k F d) < 1) :
    Function.Surjective (algebraMap k (ResidueField V)) := by
  intro w
  obtain ⟨z, rfl⟩ := residue_surjective w
  by_cases hz1 : V.valuation (z : F) < 1
  · refine ⟨0, ?_⟩
    rw [map_zero, eq_comm, residue_eq_zero_iff, V.valuation_lt_one_iff]
    exact hz1
  have hz1' : V.valuation (z : F) = 1 := le_antisymm (V.valuation_le_one z) (not_lt.mp hz1)
  obtain ⟨d, hd⟩ := h _ hz1'
  refine ⟨d, ?_⟩
  rw [IsScalarTower.algebraMap_apply k V (ResidueField V), ResidueField.algebraMap_eq, eq_comm,
    ← sub_eq_zero, ← map_sub, residue_eq_zero_iff, V.valuation_lt_one_iff]
  have hdK : ((algebraMap k V d : V) : F) = algebraMap k F d :=
    (IsScalarTower.algebraMap_apply k V F d).symm
  have hsub : ((z - algebraMap k V d : V) : F) = (z : F) - algebraMap k F d := by
    rw [← hdK]
    rfl
  rw [hsub]
  exact hd

/-- **The residue field is `k`.** In the setting of Target T4, the map from `k` to the residue field of `V` is surjective. -/
theorem algebraMap_residueField_surjective (hT : IsCompleteOverFirstLevel k V x t₁) :
    Function.Surjective (algebraMap k (ResidueField V)) :=
  algebraMap_residueField_surjective_of_forall fun _ hy => exists_sub_algebraMap_lt_one hT hy

end Values

/-! ### Dense fields -/

section Dense

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {V : ValuationSubring F}

/-- An element `t` such that each nonzero `y` has `c ∈ E` with `v(t - c) < v y` is a limit of elements of `E`. -/
theorem mem_limits_of_forall {E : IntermediateField k F} {t : F}
    (h : ∀ y : F, y ≠ 0 → ∃ c ∈ E, V.valuation (t - c) < V.valuation y) :
    t ∈ T1CompleteCase.limits V.valuation E := by
  intro γ hγ
  obtain ⟨y, rfl⟩ := V.valuation_surjective γ
  exact h y fun hy => hγ (by rw [hy, map_zero])

/-- **A field whose closure contains a dense field is dense.** Let `D` be dense in `F`, and let each element of `D` be a limit of elements of `E`. Then `E` is dense in `F`. -/
theorem denseSubfield_of_le_limits {D E : IntermediateField k F}
    (hD : DenseSubfield V.valuation D.toSubfield)
    (hDE : D ≤ T1CompleteCase.limits V.valuation E) :
    DenseSubfield V.valuation E.toSubfield := by
  intro z y hy
  obtain ⟨d, hd, hzd⟩ := hD z y hy
  obtain ⟨c, hc, hdc⟩ := T1CompleteCase.mem_limits_iff.mp (hDE hd) (V.valuation y)
    ((Valuation.ne_zero_iff _).mpr hy)
  refine ⟨c, hc, ?_⟩
  have h : z - c = (z - d) + (d - c) := by ring
  rw [h]
  exact Valuation.map_add_lt _ hzd hdc

/-- **The density of a field `E ⊇ x` with `t₁` in its closure.** In the setting of Target T4, let `E` contain the `x i`, and let `t₁` be a limit of elements of `E`. Then `E` is dense in `F`. -/
theorem denseSubfield_of_forall {m : ℕ} {x : Fin m → F} {t₁ : F}
    (hT : IsCompleteOverFirstLevel k V x t₁) {E : IntermediateField k F}
    (hxE : Set.range x ⊆ E) (ht : ∀ y : F, y ≠ 0 → ∃ c ∈ E, V.valuation (t₁ - c) < V.valuation y) :
    DenseSubfield V.valuation E.toSubfield :=
  denseSubfield_of_le_limits hT.2.2 (IntermediateField.adjoin_le_iff.mpr
    (Set.insert_subset (mem_limits_of_forall ht)
      (hxE.trans fun _ h => T1CompleteCase.le_limits _ _ h)))

end Dense

/-! ### Algebraic independence -/

section Independent

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- **The complement in an algebraically independent set.** Let `B ⊆ F` be algebraically independent over `k`, and let `S ⊆ B`. Then `B \ S` is algebraically independent over `k(S)`. -/
theorem algebraicIndependent_sdiff {S B : Set F} (hSB : S ⊆ B)
    (hB : AlgebraicIndependent k ((↑) : B → F)) :
    AlgebraicIndependent (IntermediateField.adjoin k S) ((↑) : ↥(B \ S) → F) := by
  have h := hB.adjoin_of_disjoint (s := {i : B | (i : F) ∈ S}) (t := {i : B | (i : F) ∉ S})
    (Set.disjoint_left.mpr fun _ h1 h2 => h2 h1)
  have hs : ((↑) : B → F) '' {i : B | (i : F) ∈ S} = S := by
    ext y
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hi
    · intro hy
      exact ⟨⟨y, hSB hy⟩, hy, rfl⟩
  rw [hs] at h
  rw [IntermediateField.algebraicIndependent_adjoin_iff]
  exact h.comp (fun y : ↥(B \ S) => (⟨⟨y, y.2.1⟩, y.2.2⟩ : {i : B | (i : F) ∉ S}))
    fun y y' hyy' => Subtype.ext (congrArg (fun w : {i : B | (i : F) ∉ S} => ((w : B) : F)) hyy')

/-- **A `p`-basis is a transcendence basis.** Let `F/k` be finitely generated of characteristic `p` with `trdeg_k F = n`, and let `B` be a `p`-basis of `F` with `n` elements. Then `B` is algebraically independent over `k`. -/
theorem algebraicIndependent_of_isPBasis {p : ℕ} [CharP F p] [Algebra.EssFiniteType k F] {n : ℕ}
    (htr : Algebra.trdeg k F = n) {B : Finset F} (hB : Singularity.Algebra.IsPBasis k p B)
    (hcard : B.card = n) : AlgebraicIndependent k ((↑) : ↥(B : Set F) → F) := by
  have := T1PBasisExists.isSeparable_adjoin_of_isPBasis hB
  have : Algebra.IsAlgebraic
      (IntermediateField.adjoin k (Set.range ((↑) : ↥(B : Set F) → F))) F := by
    rw [Subtype.range_coe]
    infer_instance
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range ((↑) : ↥(B : Set F) → F))) F :=
    IntermediateField.isAlgebraic_adjoin_iff_top.mp this
  refine (Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite (R := k)
    (x := ((↑) : ↥(B : Set F) → F)) ?_).1
  rw [htr]
  simp [hcard]

end Independent

/-! ### The choice of `z` and the `p`-basis -/

section Choice

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {p : ℕ} [Fact p.Prime] [IsAlgClosed k]
  [CharP k p] [CharP F p] [Algebra.EssFiniteType k F] [DecidableEq F]
  {V : ValuationSubring F} [Algebra k V] [IsScalarTower k V F] {m s : ℕ} {x : Fin m → F} {t₁ : F}

omit [Algebra.EssFiniteType k F] in
/-- **The family `x` is `p`-independent** (Volume 9, Lemma 3.57.2 of the handbook). In the setting of Target T4, the values of `x` are a basis of the value group, so `x` is `p`-independent. -/
theorem isPIndependent_image (hT : IsCompleteOverFirstLevel k V x t₁) :
    Singularity.Algebra.IsPIndependent k p (Finset.univ.image x) :=
  T1PBasisExists.isPIndependent_image (k := k) V.valuation hT.1.1 hT.1.2
    (fun _ hy => exists_value_eq hT hy)
    (T1PBasisExists.algebraicIndependent_of_isValueBasis (k := k) (V := V)
      ⟨hT.1.1, hT.1.2, fun _ hy => exists_value_eq hT hy⟩).injective

/-- **An element outside `F^p(x)`.** In the setting of Target T4 with `s ≥ 1`, there is `b ∈ F` that is not in `F^p(x) = k F^p(x)`. -/
theorem exists_not_mem_adjoin (hT : IsCompleteOverFirstLevel k V x t₁) (hs : 1 ≤ s)
    (htr : Algebra.trdeg k F = (m + s : ℕ)) :
    ∃ b : F, b ∉ IntermediateField.adjoin (Singularity.Algebra.pSubring (K := F) k p)
      ((Finset.univ.image x : Finset F) : Set F) := by
  have hinj : Function.Injective x :=
    (T1PBasisExists.algebraicIndependent_of_isValueBasis (k := k) (V := V)
      ⟨hT.1.1, hT.1.2, fun _ hy => exists_value_eq hT hy⟩).injective
  set S := Finset.univ.image x
  have hcS : S.card = m := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  obtain ⟨B, hSB, hB, hcard⟩ :=
    T1PBasisExists.exists_isPBasis_superset_of_perfectField (k := k) htr (isPIndependent_image hT)
  have hd : (B \ S).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset hSB, hcard, hcS]
    omega
  obtain ⟨b, hb⟩ := hd
  obtain ⟨hbB, hbS⟩ := Finset.mem_sdiff.mp hb
  have hb' := (Singularity.Algebra.isPIndependent_iff B).mp hB.1 b hbB
  refine ⟨b, fun h => hb' ?_⟩
  refine (IntermediateField.adjoin_le_iff.mpr ?_) h
  intro c hc
  refine IntermediateField.subset_adjoin _ _ ?_
  rw [Finset.mem_coe] at hc ⊢
  exact Finset.mem_erase.mpr ⟨fun hcb => hbS (hcb ▸ hc), hSB hc⟩

/-- **A small element outside `F^p(x)`.** In the setting of Target T4 with `m ≥ 1`, `s ≥ 1` and rank one, for each `y₀ ≠ 0` there is `w ∉ F^p(x)` with `v w < v y₀`. Take `w = c^p b` with `b ∉ F^p(x)` and `c` a power of `x₁` or of `x₁⁻¹`. -/
theorem exists_small_not_mem_adjoin (hT : IsCompleteOverFirstLevel k V x t₁) (hV : ringKrullDim V = 1)
    (hm : 0 < m) (hs : 1 ≤ s) (htr : Algebra.trdeg k F = (m + s : ℕ)) {y₀ : F} (hy₀ : y₀ ≠ 0) :
    ∃ w : F, w ∉ IntermediateField.adjoin (Singularity.Algebra.pSubring (K := F) k p)
      ((Finset.univ.image x : Finset F) : Set F) ∧ V.valuation w < V.valuation y₀ := by
  set A := IntermediateField.adjoin (Singularity.Algebra.pSubring (K := F) k p)
    ((Finset.univ.image x : Finset F) : Set F)
  obtain ⟨b, hb⟩ := exists_not_mem_adjoin (p := p) hT hs htr
  have hb0 : b ≠ 0 := fun h => hb (h ▸ zero_mem A)
  -- An element `ε ≠ 0` with `v ε < 1`.
  set i : Fin m := ⟨0, hm⟩
  have hxi1 : V.valuation (x i) ≠ 1 := by
    intro h
    have h0 := hT.1.2 (Pi.single i 1) (by
      change V.valuation (laurentMonomial x (Pi.single i 1)) = 1
      rw [laurentMonomial_single]
      exact h)
    have := congrFun h0 i
    simp at this
  obtain ⟨ε, hε0, hε⟩ : ∃ ε : F, ε ≠ 0 ∧ V.valuation ε < 1 := by
    rcases lt_or_gt_of_ne hxi1 with h | h
    · exact ⟨x i, hT.1.1 i, h⟩
    · exact ⟨(x i)⁻¹, inv_ne_zero (hT.1.1 i), (Valuation.one_lt_val_iff _ (hT.1.1 i)).mp h⟩
  have hεp : V.valuation (ε ^ p) < 1 := by
    rw [map_pow]
    exact pow_lt_one₀ zero_le hε (Fact.out : p.Prime).ne_zero
  obtain ⟨n, hn⟩ := exists_valuation_pow_lt_of_ringKrullDim_eq_one V hV hεp
    (mul_ne_zero hy₀ (inv_ne_zero hb0))
  refine ⟨(ε ^ p) ^ n * b, fun h => hb ?_, ?_⟩
  · have hc : (ε ^ p) ^ n ∈ A := by
      have hmem : (ε ^ p) ^ n ∈ Singularity.Algebra.pSubring (K := F) k p := by
        rw [← pow_mul, mul_comm, pow_mul]
        exact Singularity.Algebra.pow_mem_pSubring _
      exact IntermediateField.algebraMap_mem A ⟨_, hmem⟩
    have hc0 : (ε ^ p) ^ n ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hε0)
    have := A.mul_mem (A.inv_mem hc) h
    rwa [← mul_assoc, inv_mul_cancel₀ hc0, one_mul] at this
  · rw [map_mul]
    calc V.valuation ((ε ^ p) ^ n) * V.valuation b
        < V.valuation (y₀ * b⁻¹) * V.valuation b := by
          rw [map_pow]
          exact mul_lt_mul_of_pos_right hn
            (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hb0))
      _ = V.valuation y₀ := by
          rw [← map_mul, mul_assoc, inv_mul_cancel₀ hb0, mul_one]

/-- **The choice of `z`** (box E6, Steps 4 and 5 of the proof of Volume 9, Theorem 3.57.5 of the handbook). In the setting of Target T4 with `m ≥ 1`, `s ≥ 1` and rank one, assume the perturbation of Lemmas 3.57.3 and 3.57.4 for the data `(x, t₁)`: for each witness `y₀` of a finite distance of `t₁` from `K₀`, and each `z` with `v(z - t₁) < v y₀`, the element `t₁` is a limit of elements of `k(x, z)`. Then there is `z ∉ F^p(x)` such that `k(x, z)` is dense in `F`. -/
theorem exists_dense_not_mem_adjoin (hT : IsCompleteOverFirstLevel k V x t₁)
    (hV : ringKrullDim V = 1) (hm : 0 < m) (hs : 1 ≤ s) (htr : Algebra.trdeg k F = (m + s : ℕ))
    (hpert : ∀ y₀ : F, y₀ ≠ 0 →
      (∀ c ∈ IntermediateField.adjoin k (Set.range x), V.valuation y₀ ≤ V.valuation (t₁ - c)) →
        ∀ z : F, V.valuation (z - t₁) < V.valuation y₀ → ∀ y : F, y ≠ 0 →
          ∃ c ∈ IntermediateField.adjoin k (insert z (Set.range x)),
            V.valuation (t₁ - c) < V.valuation y) :
    ∃ z : F, z ∉ IntermediateField.adjoin (Singularity.Algebra.pSubring (K := F) k p)
      ((Finset.univ.image x : Finset F) : Set F) ∧
      DenseSubfield V.valuation (IntermediateField.adjoin k (insert z (Set.range x))).toSubfield := by
  set A := IntermediateField.adjoin (Singularity.Algebra.pSubring (K := F) k p)
    ((Finset.univ.image x : Finset F) : Set F)
  have hxE : ∀ z : F, Set.range x ⊆ IntermediateField.adjoin k (insert z (Set.range x)) :=
    fun z _ h => IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ h)
  by_cases hd : HasFiniteDistance V (IntermediateField.adjoin k (Set.range x)) t₁
  · obtain ⟨y₀, hy₀, hdist⟩ := hd
    have key : ∀ z : F, V.valuation (z - t₁) < V.valuation y₀ → z ∉ A →
        ∃ z : F, z ∉ A ∧ DenseSubfield V.valuation
          (IntermediateField.adjoin k (insert z (Set.range x))).toSubfield :=
      fun z hz hzA => ⟨z, hzA, denseSubfield_of_forall hT (hxE z) (hpert y₀ hy₀ hdist z hz)⟩
    by_cases ht : t₁ ∈ A
    · obtain ⟨w, hwA, hw⟩ := exists_small_not_mem_adjoin hT hV hm hs htr hy₀
      refine key (t₁ + w) (by rwa [add_sub_cancel_left]) fun h => hwA ?_
      have := A.sub_mem h ht
      rwa [add_sub_cancel_left] at this
    · refine key t₁ ?_ ht
      rw [sub_self, map_zero]
      exact zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hy₀)
  · simp only [HasFiniteDistance, not_exists, not_and, not_forall, not_le] at hd
    obtain ⟨b, hb⟩ := exists_not_mem_adjoin (p := p) hT hs htr
    refine ⟨b, hb, ?_⟩
    have hK₀ : DenseSubfield V.valuation (IntermediateField.adjoin k (Set.range x)).toSubfield :=
      denseSubfield_of_forall hT (fun _ h => IntermediateField.subset_adjoin _ _ h)
        fun y hy => by
          obtain ⟨c, hc, h⟩ := hd y hy
          exact ⟨c, hc, h⟩
    exact hK₀.of_le fun _ h => IntermediateField.adjoin_le_iff.mpr (hxE b) h

/-- **The `p`-basis through `(x, z)`** (boxes D3 and D4, Volume 9, Lemma 3.57.2 and Step 3 of the proof of Theorem 3.57.5 of the handbook). In the setting of Target T4, let `z ∉ F^p(x)`. Then `z` is transcendental over `K₀ = k(x)`, and there is a set `Y ⊆ F` that is algebraically independent over `E' = k(x, z)` such that `F` is finite and separable over `k(E' ∪ Y)`. The set `Y` is the rest of a `p`-basis of `F` that contains `(x, z)`. -/
theorem exists_completion_data (hT : IsCompleteOverFirstLevel k V x t₁)
    (htr : Algebra.trdeg k F = (m + s : ℕ)) {z : F}
    (hz : z ∉ IntermediateField.adjoin (Singularity.Algebra.pSubring (K := F) k p)
      ((Finset.univ.image x : Finset F) : Set F)) :
    Transcendental (IntermediateField.adjoin k (Set.range x)) z ∧
      ∃ Y : Set F, AlgebraicIndependent (IntermediateField.adjoin k (insert z (Set.range x)))
          ((↑) : Y → F) ∧
        FiniteDimensional (IntermediateField.adjoin k
          ((IntermediateField.adjoin k (insert z (Set.range x)) : Set F) ∪ Y)) F ∧
        Algebra.IsSeparable (IntermediateField.adjoin k
          ((IntermediateField.adjoin k (insert z (Set.range x)) : Set F) ∪ Y)) F := by
  set S := Finset.univ.image x
  have hS := isPIndependent_image (p := p) hT
  have hzS : z ∉ S := fun h => hz (IntermediateField.subset_adjoin _ _ (Finset.mem_coe.mpr h))
  have hS' : Singularity.Algebra.IsPIndependent k p (insert z S) := by
    rw [Singularity.Algebra.isPIndependent_iff_finrank] at hS ⊢
    rw [Singularity.Algebra.finrank_adjoin_insert hz, hS, Finset.card_insert_of_notMem hzS,
      pow_succ']
  obtain ⟨B, hsub, hB, hcard⟩ :=
    T1PBasisExists.exists_isPBasis_superset_of_perfectField (k := k) htr hS'
  have hBind := algebraicIndependent_of_isPBasis htr hB hcard
  have hcoe : ((insert z S : Finset F) : Set F) = insert z (Set.range x) := by
    simp [S]
  have hsubset : insert z (Set.range x) ⊆ (B : Set F) := by
    rw [← hcoe]
    exact Finset.coe_subset.mpr hsub
  have hzx : z ∉ Set.range x := by
    rintro ⟨i, rfl⟩
    exact hzS (Finset.mem_image_of_mem x (Finset.mem_univ i))
  refine ⟨(algebraicIndependent_sdiff ((Set.subset_insert _ _).trans hsubset) hBind).transcendental
    ⟨z, hsubset (Set.mem_insert _ _), hzx⟩, (B : Set F) \ insert z (Set.range x),
    algebraicIndependent_sdiff hsubset hBind, ?_⟩
  have hEq : IntermediateField.adjoin k
      ((IntermediateField.adjoin k (insert z (Set.range x)) : Set F) ∪
        ((B : Set F) \ insert z (Set.range x))) = IntermediateField.adjoin k (B : Set F) := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      refine Set.union_subset ?_ ?_
      · exact IntermediateField.adjoin_le_iff.mpr
          (hsubset.trans (IntermediateField.subset_adjoin _ _))
      · exact Set.sdiff_subset.trans (IntermediateField.subset_adjoin _ _)
    · rw [IntermediateField.adjoin_le_iff]
      intro b hb
      by_cases hbS : b ∈ insert z (Set.range x)
      · exact IntermediateField.subset_adjoin _ _ (Or.inl (IntermediateField.subset_adjoin _ _ hbS))
      · exact IntermediateField.subset_adjoin _ _ (Or.inr ⟨hb, hbS⟩)
  have hsep := T1PBasisExists.isSeparable_adjoin_of_isPBasis hB
  have : Algebra.EssFiniteType (IntermediateField.adjoin k (B : Set F)) F :=
    Algebra.EssFiniteType.of_comp k _ F
  have hfin : FiniteDimensional (IntermediateField.adjoin k (B : Set F)) F :=
    Algebra.finite_of_essFiniteType_of_isAlgebraic
  rw [hEq]
  exact ⟨hfin, hsep⟩

end Choice

end T4PBasis

end Singularity
