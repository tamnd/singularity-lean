/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Singularity.Valuation.DefectlessOfAlgMaxFinite
import Singularity.Valuation.T3KnafKuhlmannFromStability

/-!
# The finite extensions of the henselization of a monomial field are algebraically maximal

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box L2, module M2. It proves Proposition 5.11.6 of Volume 9 of the handbook in the form that the proof of Theorem 5.11.9, part 1, and Corollary 5.12.4, part 1, use: each finite extension of `H = h_Ω(k(z))` in `Ω` is algebraically maximal, when the values of `z` are free.

## The setting

Let `k` be algebraically closed, and let `Ω` be algebraically closed with a valuation ring `W` that is trivial on `k` and has the residue field `k`. Let `z_1, ..., z_m ∈ Ω` be nonzero with values that are linearly independent over `ℤ` (`HasFreeValues`). All fields are subfields of `Ω`, with the restriction of the valuation of `W`.

## Main results

* `isAlgebraic_adjoin_of_isAlgebraic`: the exchange property of transcendence bases. If `w_1, ..., w_m` are algebraically independent and algebraic over `k(z_1, ..., z_m)`, then each element that is algebraic over `k(z)` is algebraic over `k(w)`.
* `valueGroup_henselization_le`: the henselization has the value group of the base.
* `isAlgebraic_of_le_henselization`: a finite extension of `h_Ω(K)` is algebraic over `K`.
* `exists_eq_henselization`: Proposition 5.11.6. Let `F` be a finite extension of `H = h_Ω(k(z))`. Then there are nonzero `w_1, ..., w_m ∈ F` with free values such that `F = h_Ω(k(w))`. The algebraic maximality of the henselizations of the fields `k(w)` is a hypothesis of this theorem.
* `isAlgebraicallyMaximalIn_of_le_henselization`: for `k` of characteristic `p > 0` and a valuation of rank one, each finite extension of `H` in `Ω` is algebraically maximal.

## The proof

Let `F` be a finite extension of `H`. Then `F` is henselian (Volume 9, Theorem 4.2.11, part 4). The index `n = (Γ_F : Γ_H)` is finite by the fundamental inequality, and `Γ_H = Γ_{k(z)} = ⊕ ℤ v(z_i)` (Lemma 5.11.1, part 1, and Volume 3, Theorem 3.4.11). So `n Γ_F` is in a free group of rank `m`, and `Γ_F` is free of rank `m` (Lemma 3.55.6, part 4). Let `w_1, ..., w_m ∈ F` have the values of a basis of `Γ_F`. Their values are free, so they are algebraically independent (Section 3.53). The field `F` is henselian and contains `k(w)`, so `H' = h_Ω(k(w)) ⊆ F`. The field `F` is algebraic over `k(z)`, and the `m` elements `w_i` are algebraically independent, so `F` is algebraic over `k(w)` by the exchange property. The value group of `F` is `Γ_{k(w)}`, and the residue field of `F` is `k`, so `F` is an immediate algebraic extension of `H'`. The field `H'` is algebraically maximal (Lemma 5.11.1, part 2, which is `Singularity.isAlgebraicallyMaximalIn_henselization_of_hasFreeValues` in Lean). So `F = H'`, and `F` is algebraically maximal.

## The scope

* The results use no quoted literature and no named hypothesis.
* The last theorem needs a valuation of rank one (`MulArchimedean`) and a prime characteristic `p`, because `Singularity.isAlgebraicallyMaximalIn_henselization_of_hasFreeValues` needs them. In Lean, its proof goes through a model in locally finite Hahn series, and these series need an archimedean value group.

## References

* The handbook, Volume 9, Section 5.11: Lemma 5.11.1, parts 1 and 2, Proposition 5.11.6 and Theorem 5.11.9, part 1. Section 5.12: Corollary 5.12.4, part 1. Lemma 3.55.6, part 4, Section 3.53, Theorem 4.2.10 (the fundamental inequality) and Theorem 4.2.11, part 4.
* The handbook, Volume 3, Theorem 3.4.11 (the henselization is an immediate extension).
-/

open IntermediateField Module

namespace Singularity

namespace MonomialFiniteExtAlgMax

open T1DescentAssembly T3KnafKuhlmannFromStability UnionLevels

/-! ### The exchange property -/

section Exchange

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]

/-- **The exchange property** (the count of the transcendence degree in Proposition 5.11.6 of Volume 9 of the handbook). Let `w_1, ..., w_m` be algebraically independent over `k`, and let each `w_i` be algebraic over `k(z_1, ..., z_m)`. Then each element `a` that is algebraic over `k(z)` is algebraic over `k(w)`. Otherwise `a, w_1, ..., w_m` are `m + 1` algebraically independent elements in the algebraic closure of `k(z)`, which has the transcendence degree at most `m`. -/
theorem isAlgebraic_adjoin_of_isAlgebraic {m : ℕ} {z w : Fin m → Ω}
    (hw : AlgebraicIndependent k w) (hwz : ∀ i, IsAlgebraic (adjoin k (Set.range z)) (w i))
    {a : Ω} (ha : IsAlgebraic (adjoin k (Set.range z)) a) :
    IsAlgebraic (adjoin k (Set.range w)) a := by
  rw [isAlgebraic_adjoin_iff]
  by_contra htrans
  have hopt : AlgebraicIndependent k fun o : Option (Fin m) => o.elim a w :=
    AlgebraicIndependent.option_iff.2 ⟨hw, htrans⟩
  set M := AlgebraicIndependent.matroid k Ω
  have hsub : Set.range (fun o : Option (Fin m) => o.elim a w) ⊆ M.closure (Set.range z) := by
    rw [AlgebraicIndependent.matroid_closure_eq]
    rintro _ ⟨o, rfl⟩
    rw [SetLike.mem_coe, Subalgebra.mem_algebraicClosure]
    cases o with
    | none => exact isAlgebraic_adjoin_iff.1 ha
    | some i => exact isAlgebraic_adjoin_iff.1 (hwz i)
  have hind : M.Indep (Set.range fun o : Option (Fin m) => o.elim a w) :=
    AlgebraicIndependent.matroid_indep_iff.2 hopt.to_subtype_range
  have h1 := hind.encard_le_eRk_of_subset hsub
  rw [Matroid.eRk_closure_eq, hopt.injective.encard_range] at h1
  have h2 : (Set.range z).encard ≤ m := by
    rw [← Set.image_univ]
    calc (z '' Set.univ).encard ≤ (Set.univ : Set (Fin m)).encard := Set.encard_image_le _ _
      _ = m := by simp
  have h3 := (h1.trans (M.eRk_le_encard _)).trans h2
  simp at h3
  have h4 : ((m + 1 : ℕ) : ℕ∞) ≤ m := by exact_mod_cast h3
  exact absurd (ENat.natCast_le_natCast.1 h4) (by omega)

end Exchange

/-! ### The henselization -/

section Henselization

variable {k Ω : Type*} [Field k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] {W : ValuationSubring Ω}

/-- The henselization is henselian, in the form of `Subfield`. -/
theorem henselianLocalRing_henselization (K : IntermediateField k Ω) :
    HenselianLocalRing (W.comap (algebraMap (henselization W.valuation K).toSubfield Ω)) := by
  have h := (isHenselizationIn_henselization W.valuation K).isHenselianIn
  unfold IsHenselianIn at h
  rw [ValuationSubring.valuationSubring_valuation] at h
  exact h

/-- **The henselization has the value group of the base** (Volume 3, Theorem 3.4.11 of the handbook). -/
theorem valueGroup_henselization_le (K : IntermediateField k Ω) :
    valueGroup W (henselization W.valuation K).toSubfield ≤ valueGroup W K.toSubfield := by
  rintro a ⟨x, hx, hxa⟩
  have hx' : x ∈ henselizationOver (F := K) W := by
    change x ∈ henselization W.valuation K at hx
    rwa [henselization, mem_restrictScalars, ValuationSubring.valuationSubring_valuation] at hx
  obtain ⟨c, hc⟩ := exists_valuation_algebraMap_eq_of_mem_henselizationOver W hx'
  exact ⟨algebraMap K Ω c, c.2, hc.trans hxa⟩

omit [IsAlgClosed Ω] in
/-- **A finite extension of the henselization is algebraic over the base.** Let `F` be finite over `h_Ω(K)`. Then each element of `F` is algebraic over `K`. The henselization is in the separable closure of `K`, so it is algebraic over `K`. -/
theorem isAlgebraic_of_le_henselization (K : IntermediateField k Ω) {F : Subfield Ω}
    (hHF : (henselization W.valuation K).toSubfield ≤ F)
    (hfin : (henselization W.valuation K).toSubfield.relfinrank F ≠ 0) {x : Ω} (hx : x ∈ F) :
    IsAlgebraic K x := by
  have : FiniteDimensional (henselization W.valuation K).toSubfield (Subfield.extendScalars hHF) :=
    (relfinrank_ne_zero_iff hHF).1 hfin
  have hint : IsIntegral (henselization W.valuation K).toSubfield x :=
    (IsIntegral.of_finite _ (⟨x, hx⟩ : Subfield.extendScalars hHF)).map
      (Subfield.extendScalars hHF).val
  have hint' : IsIntegral (henselizationOver (F := K) W.valuation.valuationSubring) x := hint
  have : Algebra.IsAlgebraic K (henselizationOver (F := K) W.valuation.valuationSubring) := by
    refine ⟨fun y => ?_⟩
    have hy := (mem_separableClosure_iff.1 (henselizationOver_le_separableClosure (F := K)
      W.valuation.valuationSubring y.2)).isIntegral.isAlgebraic
    exact (IntermediateField.isAlgebraic_iff).2 hy
  exact hint'.isAlgebraic.restrictScalars K

end Henselization

/-! ### Proposition 5.11.6 -/

section Main

variable {k Ω : Type*} [Field k] [IsAlgClosed k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω]
  {W : ValuationSubring Ω}

omit [IsAlgClosed k] in
/-- **A finite extension of `h_Ω(k(z))` is the henselization of a monomial field** (Volume 9, Proposition 5.11.6 of the handbook). Let the valuation be trivial on `k` with the residue field `k`, and let `z_1, ..., z_m` be nonzero with free values. Assume that `h_Ω(k(w))` is algebraically maximal for each algebraically independent `w_1, ..., w_m` with free values (Lemma 5.11.1, part 2). Let `F` be finite over `H = h_Ω(k(z))`. Then there are nonzero `w_1, ..., w_m ∈ F` with free values such that `F = h_Ω(k(w))`.

The value group `Γ_F` is free of rank `m`, and the `w_i` have the values of a basis of `Γ_F`. The field `F` is henselian, so `h_Ω(k(w)) ⊆ F`. The field `F` is algebraic over `k(z)`, so it is algebraic over `k(w)` by the exchange property. It is immediate over `h_Ω(k(w))`, so it is `h_Ω(k(w))`. -/
theorem exists_eq_henselization (hk : ∀ c : k, c ≠ 0 → W.valuation (algebraMap k Ω c) = 1)
    (hres : ∀ a ∈ W, ∃ c : k, W.valuation (a - algebraMap k Ω c) < 1) {m : ℕ}
    (hmaxH : ∀ y : Fin m → Ω, AlgebraicIndependent k y → HasFreeValues W y →
      IsAlgebraicallyMaximalIn (henselization W.valuation (adjoin k (Set.range y))).toSubfield
        W.valuation)
    {z : Fin m → Ω} (hz0 : ∀ i, z i ≠ 0) (hfree : HasFreeValues W z) {F : Subfield Ω}
    (hHF : (henselization W.valuation (adjoin k (Set.range z))).toSubfield ≤ F)
    (hfin : (henselization W.valuation (adjoin k (Set.range z))).toSubfield.relfinrank F ≠ 0) :
    ∃ w : Fin m → Ω, (∀ i, w i ∈ F) ∧ (∀ i, w i ≠ 0) ∧ HasFreeValues W w ∧
      F = (henselization W.valuation (adjoin k (Set.range w))).toSubfield := by
  classical
  set K0 := adjoin k (Set.range z) with hK0
  set H := henselization W.valuation K0 with hH
  have hK0H := isHenselizationIn_henselization W.valuation K0
  -- The field `F` is henselian.
  have : HenselianLocalRing (W.comap (algebraMap H.toSubfield Ω)) :=
    henselianLocalRing_henselization K0
  have hFhens : HenselianLocalRing (W.comap (algebraMap F Ω)) :=
    DefectlessOfAlgMaxFinite.henselianLocalRing_of_le W hHF hfin
  have hzF : ∀ i, z i ∈ F := fun i => hHF (hK0H.le (subset_adjoin k _ ⟨i, rfl⟩))
  -- The value group of `F` is free of rank `m`.
  obtain ⟨b, hbG, hbind, hbspan⟩ := exists_basis_of_nsmul_mem_span
    ((hasFreeValues_iff hz0).1 hfree) (G := (valueGroup W F).toIntSubmodule)
    (fun i => addValue_mem_valueGroup (hzF i)) (relIndex_le_relfinrank (V := W) hHF hfin).2
    fun a ha => mem_span_of_mem_valueGroup_adjoin hk hz0 hfree
      (valueGroup_henselization_le K0 (AddSubgroup.nsmul_relIndex_mem _ ha))
  choose w hwF hw0 hwb using fun i => exists_addValue_eq (hbG i)
  have hwb' : (fun i => addValue W (w i)) = b := funext hwb
  have hwfree : HasFreeValues W w := by
    rw [hasFreeValues_iff hw0, hwb']
    exact hbind
  have hwind := algebraicIndependent_of_valuation_laurentMonomial W hw0 hk hwfree
  set K1 := adjoin k (Set.range w) with hK1
  set H1 := henselization W.valuation K1 with hH1
  have hK1H1 := isHenselizationIn_henselization W.valuation K1
  -- The field `F` contains `h_Ω(k(w))`.
  have hkF : ∀ c : k, algebraMap k Ω c ∈ F := fun c => hHF (H.algebraMap_mem c)
  have hH1F : H1 ≤ F.toIntermediateField hkF := by
    refine hK1H1.le_of_isHenselianIn _ ?_ ?_
    · unfold IsHenselianIn
      rw [ValuationSubring.valuationSubring_valuation]
      exact hFhens
    · rw [adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      exact hwF i
  have hle : H1.toSubfield ≤ F := fun x hx => hH1F hx
  -- The field `F` is algebraic over `h_Ω(k(w))`.
  have halgF : ∀ x ∈ F, IsAlgebraic K0 x := fun x hx => isAlgebraic_of_le_henselization K0 hHF hfin hx
  have halg1 : ∀ x ∈ F, IsAlgebraic H1 x := fun x hx =>
    (isIntegral_of_le hK1H1.le (isAlgebraic_adjoin_of_isAlgebraic hwind
      (fun i => halgF _ (hwF i)) (halgF x hx)).isIntegral).isAlgebraic
  -- The value group of `F` is the value group of `k(w)`.
  have hspan : Submodule.span ℤ (Set.range b) ≤ (valueGroup W K1.toSubfield).toIntSubmodule := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [← hwb i]
    exact addValue_mem_valueGroup (subset_adjoin k (Set.range w) ⟨i, rfl⟩)
  -- The field `F` is an immediate algebraic extension of `h_Ω(k(w))`.
  have hFH1 : F ≤ H1.toSubfield := by
    set E := Subfield.extendScalars hle with hE
    have halgE : Algebra.IsAlgebraic H1.toSubfield E :=
      ⟨fun y => (IntermediateField.isAlgebraic_iff).2 (halg1 y y.2)⟩
    have himm : IsImmediateIn W.valuation E := by
      refine ⟨fun y hy hy0 => ?_, fun y _ hy1 => ?_⟩
      · obtain ⟨x, hx, hx0, hxa⟩ := exists_addValue_eq
          (hspan (hbspan _ (addValue_mem_valueGroup (S := F) hy)))
        refine ⟨⟨x, hK1H1.le hx⟩, ?_⟩
        rw [Subfield.algebraMap_ofSubfield]
        exact ((addValue_eq_iff hx0 hy0).1 hxa).symm
      · obtain ⟨c, hc⟩ := hres y ((W.valuation_le_one_iff y).1 hy1.le)
        exact ⟨⟨algebraMap k Ω c, H1.algebraMap_mem c⟩, hc⟩
    have hbot := hmaxH w hwind hwfree E halgE himm
    intro y hy
    have hyE : y ∈ E := hy
    rw [hbot, IntermediateField.mem_bot] at hyE
    obtain ⟨c, rfl⟩ := hyE
    exact c.2
  exact ⟨w, hwF, hw0, hwfree, le_antisymm hFH1 hle⟩

/-- **The finite extensions of `h_Ω(k(z))` are algebraically maximal** (Volume 9 of the handbook, the first half of the proof of Theorem 5.11.9, part 1, with Proposition 5.11.6). Let `k` be algebraically closed of characteristic `p > 0`, let the valuation have rank one and be trivial on `k` with the residue field `k`, and let `z_1, ..., z_m` be nonzero with free values. Then each finite extension `F` of `H = h_Ω(k(z))` in `Ω` is algebraically maximal. By `exists_eq_henselization`, the field `F` is `h_Ω(k(w))` for some `w` with free values, and `Singularity.isAlgebraicallyMaximalIn_henselization_of_hasFreeValues` (Lemma 5.11.1, part 2) applies. -/
theorem isAlgebraicallyMaximalIn_of_le_henselization (p : ℕ) [Fact p.Prime] [CharP k p]
    [MulArchimedean W.ValueGroupˣ] (hk : ∀ c : k, c ≠ 0 → W.valuation (algebraMap k Ω c) = 1)
    (hres : ∀ a ∈ W, ∃ c : k, W.valuation (a - algebraMap k Ω c) < 1) {m : ℕ}
    {z : Fin m → Ω} (hz0 : ∀ i, z i ≠ 0) (hfree : HasFreeValues W z) {F : Subfield Ω}
    (hHF : (henselization W.valuation (adjoin k (Set.range z))).toSubfield ≤ F)
    (hfin : (henselization W.valuation (adjoin k (Set.range z))).toSubfield.relfinrank F ≠ 0) :
    IsAlgebraicallyMaximalIn F W.valuation := by
  have hmaxH : ∀ y : Fin m → Ω, AlgebraicIndependent k y → HasFreeValues W y →
      IsAlgebraicallyMaximalIn (henselization W.valuation (adjoin k (Set.range y))).toSubfield
        W.valuation := fun y hy hyfree =>
    isAlgebraicallyMaximalIn_henselization_of_hasFreeValues p hk hy hyfree
  obtain ⟨w, -, hw0, hwfree, rfl⟩ := exists_eq_henselization hk hres hmaxH hz0 hfree hHF hfin
  exact hmaxH w (algebraicIndependent_of_valuation_laurentMonomial W hw0 hk hwfree) hwfree

end Main

end MonomialFiniteExtAlgMax

end Singularity
