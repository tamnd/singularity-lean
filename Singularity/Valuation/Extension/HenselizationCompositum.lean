/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.Extension.Defect
import Singularity.Valuation.Extension.EtaleLemma

/-!
# The henselization of a finite extension and the degree formula

Volume 3, Section 3.4 of the handbook constructs the henselization, and Volume 3, Definition 3.2.1 defines the defect `d` of a finite extension `K/K_0` by `[K^h : K_0^h] = e f d`. Volume 5, Lemma 1.3.3 (the étale lemma) uses the hypothesis `e = d = 1`. This file proves that the henselization of `K` is the compositum `H K` of `K` with the henselization `H` of `K_0`, and the degree formula. With them, the étale lemma of `Singularity.Valuation.Extension.EtaleLemma` holds in the form of the handbook.

Let `Ω` be an algebraically closed field with a valuation subring `W`, let `F ⊆ Ω` be a field, and let `K ⊆ Ω` be an algebraic extension of `F`. Let `H = Singularity.henselizationOver W` be the henselization of `F` in `Ω`, and let `K^h` be the henselization of `K`.

1. `H K ⊆ K^h`, because `K^h` is henselian and contains `F`, so it contains `H` by the minimality of `H`.
2. `K^h ⊆ H K`, because `H K` is algebraic over the henselian field `H`, so it is henselian (`Singularity.henselianLocalRing_of_isAlgebraic`). It contains `K`, so it contains `K^h` by the minimality of `K^h`.
3. The henselizations are immediate (`Singularity.exists_valuation_algebraMap_eq_of_mem_henselizationOver` and `Singularity.exists_valuation_sub_lt_one_of_mem_henselizationOver`). So `K^h/H` has the ramification index `e` and the residue degree `f` of `K/F`.
4. Let `d` be the defect of `K^h/H` (`Singularity.henselizationDefect`). The degree formula `e f d = [K^h : H]` of `Singularity.Valuation.Defect` gives `[K^h : K_0^h] = e f d`, with `e` and `f` of `K/F`.
5. The residue fields of `W ∩ F` and `W ∩ K` are isomorphic to the residue subfields of `F` and `K` in the residue field of `W`. So `f` is the degree of the residue extension of `W ∩ K` over `W ∩ F`. If `e = d = 1`, then `[H(K) : H] = f`, and the hypothesis of `Singularity.exists_etaleGenerator_of_finrank_adjoin_henselizationOver_le` holds.

The extension `K/F` need not be separable. In the étale lemma, separability of `K/F` is a consequence (`Singularity.isSeparable_of_finrank_adjoin_henselizationOver_le`).

## Main results

* `Singularity.restrictScalars_henselizationOver_eq_sup`: `K^h = H ⊔ K` for an algebraic extension `K/F` (Volume 3, Section 3.4).
* `Singularity.restrictScalars_henselizationOver_eq_adjoin`: `K^h = H(K)`.
* `Singularity.ramificationIndex_henselizationOver` and `Singularity.residueDegree_henselizationOver`: `K^h/H` has the ramification index and the residue degree of `K/F`.
* `Singularity.henselizationDefect`: the defect `d` of `K/F`, defined as the defect of `K^h/H`.
* `Singularity.ramificationIndex_mul_residueDegree_mul_henselizationDefect`: the degree formula `[K^h : K_0^h] = e f d` (Volume 3, Definition 3.2.1).
* `Singularity.one_le_henselizationDefect`: `d ≥ 1`.
* `Singularity.finrank_adjoin_henselizationOver_eq_residueDegree_iff`: `[K^h : K_0^h] = f` if and only if `e = 1` and `d = 1`.
* `Singularity.finrank_residueField_eq_residueDegree`: `f` is the degree of the residue extension of `W ∩ K` over `W ∩ F`.
* `Singularity.exists_etaleGenerator_of_ramificationIndex_eq_one_of_henselizationDefect_eq_one`: Volume 5, Lemma 1.3.3, second part. If `e = 1`, `d = 1` and the residue extension is separable, then `K/F` has an étale generator.
* `Singularity.hasLocalUniformization_of_ramificationIndex_eq_one_of_henselizationDefect_eq_one`: under the same hypotheses, local uniformization goes up from `W ∩ F` to `W ∩ K`.

## What is not proved

* Ostrowski's theorem (Volume 3, Theorem 3.1.4): `d` is a power of the residue characteristic exponent. Here `d` is a rational number with `d ≥ 1`.
* Kuhlmann's generalized stability theorem ([Kuh10, Theorem 1.1], Volume 5, Theorem 2.2.2). So the claim of Volume 5, Section 1.3 that `d = 1` for the extension `K/K_0` of the proof is not proved here. It is a hypothesis of the étale lemma.
* The field `Ω` is algebraically closed, not only separably closed, because the minimality of the henselization (`Singularity.henselizationOver_le`) uses it.
* Local uniformization in characteristic `p` in dimension 4 or more is open. This file does not prove it.

## References

* [EP05] A. J. Engler and A. Prestel, *Valued Fields*, Springer (2005), Sections 5.2 and 5.3.
* [CP19] V. Cossart and O. Piltant, *Resolution of singularities of arithmetical threefolds*, J. Algebra 529 (2019), Lemma 4.3.
* [Kuh10] F.-V. Kuhlmann, *Elimination of ramification I: the generalized stability theorem*, Trans. Amer. Math. Soc. 362 (2010), Theorem 1.1.
-/

open IntermediateField IsLocalRing Module

namespace Singularity

section Immediate

variable {Ω : Type*} [Field Ω] (W : ValuationSubring Ω)

/-- If each element of `T` has the value of an element of `S ⊆ T`, then `Γ_T = Γ_S`. -/
theorem valueGroup_eq_of_forall_exists_valuation_eq {S T : Subfield Ω} (hST : S ≤ T)
    (h : ∀ x ∈ T, ∃ c ∈ S, W.valuation c = W.valuation x) :
    UnionLevels.valueGroup W T = UnionLevels.valueGroup W S := by
  refine le_antisymm ?_ (UnionLevels.valueGroup_mono hST)
  rintro a ⟨x, hx, hxa⟩
  obtain ⟨c, hc, hcx⟩ := h x hx
  exact ⟨c, hc, hcx.trans hxa⟩

/-- If each element of `T` of value `1` is congruent to an element of `S ⊆ T`, then `κ_T = κ_S`. -/
theorem residueSubfield_eq_of_residueOver {S T : Subfield Ω} (hST : S ≤ T)
    (h : UnionLevels.ResidueOver W S T) :
    UnionLevels.residueSubfield W T = UnionLevels.residueSubfield W S :=
  le_antisymm (UnionLevels.residueSubfield_le_of_residueOver h)
    (Valuation.residueSubfield_mono hST)

end Immediate

section Henselization

variable {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω] (W : ValuationSubring Ω)

/-- For an intermediate field `K` of `Ω/F`, the field `K` as an intermediate field of `Ω/K` is `⊥`. -/
theorem bot_toSubfield_eq (K : IntermediateField F Ω) :
    (⊥ : IntermediateField K Ω).toSubfield = K.toSubfield :=
  calc (⊥ : IntermediateField K Ω).toSubfield
      = ((⊥ : IntermediateField K Ω).restrictScalars F).toSubfield :=
        (restrictScalars_toSubfield F).symm
    _ = K.toSubfield := by rw [restrictScalars_bot_eq_self]

/-- The field `K` lies in its henselization `K^h`. -/
theorem le_restrictScalars_henselizationOver (K : IntermediateField F Ω) :
    K ≤ (henselizationOver (F := K) W).restrictScalars F :=
  fun x hx => (henselizationOver (F := K) W).algebraMap_mem ⟨x, hx⟩

/-- **The defect of a finite extension** `K/F` in `Ω` (Volume 3, Definition 3.2.1 of the handbook). It is the defect `d = [K^h : H] / (e f)` of the henselization `K^h` of `K` over the henselization `H` of `F`, for the valuation of `W`. -/
noncomputable def henselizationDefect (K : IntermediateField F Ω) : ℚ :=
  Valuation.defect W (henselizationOver (F := F) W).toSubfield
    ((henselizationOver (F := K) W).restrictScalars F).toSubfield

variable [IsSepClosed Ω]

/-- **The henselization has the value group of the base:** `Γ_H = Γ_F`. -/
theorem valueGroup_henselizationOver :
    UnionLevels.valueGroup W (henselizationOver (F := F) W).toSubfield =
      UnionLevels.valueGroup W (⊥ : IntermediateField F Ω).toSubfield :=
  valueGroup_eq_of_forall_exists_valuation_eq W
    (fun _ hx => (bot_le : ⊥ ≤ henselizationOver (F := F) W) hx) fun x hx => by
      obtain ⟨c, hc⟩ := exists_valuation_algebraMap_eq_of_mem_henselizationOver (F := F) W hx
      exact ⟨algebraMap F Ω c, IntermediateField.algebraMap_mem ⊥ c, hc⟩

/-- **The henselization has the residue field of the base:** `κ_H = κ_F`. -/
theorem residueSubfield_henselizationOver :
    UnionLevels.residueSubfield W (henselizationOver (F := F) W).toSubfield =
      UnionLevels.residueSubfield W (⊥ : IntermediateField F Ω).toSubfield :=
  residueSubfield_eq_of_residueOver W
    (fun _ hx => (bot_le : ⊥ ≤ henselizationOver (F := F) W) hx) fun y hy hy1 => by
      obtain ⟨c, -, hc⟩ := exists_valuation_sub_lt_one_of_mem_henselizationOver (F := F) W hy
        ((W.valuation_le_one_iff y).1 hy1.le)
      exact ⟨algebraMap F Ω c, IntermediateField.algebraMap_mem ⊥ c, hc⟩

/-- The henselization `K^h` has the value group of `K`. -/
theorem valueGroup_restrictScalars_henselizationOver (K : IntermediateField F Ω) :
    UnionLevels.valueGroup W ((henselizationOver (F := K) W).restrictScalars F).toSubfield =
      UnionLevels.valueGroup W K.toSubfield := by
  rw [restrictScalars_toSubfield, valueGroup_henselizationOver (F := K) W, bot_toSubfield_eq K]

/-- The henselization `K^h` has the residue field of `K`. -/
theorem residueSubfield_restrictScalars_henselizationOver (K : IntermediateField F Ω) :
    UnionLevels.residueSubfield W ((henselizationOver (F := K) W).restrictScalars F).toSubfield =
      UnionLevels.residueSubfield W K.toSubfield := by
  rw [restrictScalars_toSubfield, residueSubfield_henselizationOver (F := K) W,
    bot_toSubfield_eq K]

/-- **The ramification index does not change under henselization.** The ramification index of `K^h` over the henselization `H` of `F` is the ramification index `e` of `K/F`. -/
theorem ramificationIndex_henselizationOver (K : IntermediateField F Ω) :
    Valuation.ramificationIndex W (henselizationOver (F := F) W).toSubfield
        ((henselizationOver (F := K) W).restrictScalars F).toSubfield =
      Valuation.ramificationIndex W (⊥ : IntermediateField F Ω).toSubfield K.toSubfield := by
  unfold Valuation.ramificationIndex
  rw [valueGroup_henselizationOver (F := F) W, valueGroup_restrictScalars_henselizationOver W K]

/-- **The residue degree does not change under henselization.** The residue degree of `K^h` over the henselization `H` of `F` is the residue degree `f` of `K/F`. -/
theorem residueDegree_henselizationOver (K : IntermediateField F Ω) :
    Valuation.residueDegree W (henselizationOver (F := F) W).toSubfield
        ((henselizationOver (F := K) W).restrictScalars F).toSubfield =
      Valuation.residueDegree W (⊥ : IntermediateField F Ω).toSubfield K.toSubfield := by
  unfold Valuation.residueDegree
  rw [residueSubfield_henselizationOver (F := F) W,
    residueSubfield_restrictScalars_henselizationOver W K]

end Henselization

section Compositum

variable {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω] [IsAlgClosed Ω] (W : ValuationSubring Ω)

/-- The henselization `H` of `F` lies in the henselization `K^h` of `K`, because `K^h` is henselian. -/
theorem henselizationOver_le_restrictScalars (K : IntermediateField F Ω) :
    henselizationOver (F := F) W ≤ (henselizationOver (F := K) W).restrictScalars F := by
  have : HenselianLocalRing
      (W.comap (algebraMap ((henselizationOver (F := K) W).restrictScalars F) Ω)) :=
    henselianLocalRing_henselizationOver (F := K) W
  exact henselizationOver_le (F := F) W _

/-- The henselization `K^h` of an algebraic extension `K/F` lies in `H ⊔ K`, because `H ⊔ K` is algebraic over the henselian field `H`, so it is henselian. -/
theorem restrictScalars_henselizationOver_le_sup (K : IntermediateField F Ω)
    [Algebra.IsAlgebraic F K] :
    (henselizationOver (F := K) W).restrictScalars F ≤ henselizationOver (F := F) W ⊔ K := by
  set H := henselizationOver (F := F) W with hH
  set E : IntermediateField H Ω := adjoin H (K : Set Ω) with hE
  have hEK : E.restrictScalars F = H ⊔ K := by
    rw [hE, restrictScalars_adjoin_eq_sup, adjoin_self]
  have hint : ∀ x ∈ (K : Set Ω), IsIntegral H x := fun x hx => by
    have h1 : IsIntegral F (algebraMap K Ω ⟨x, hx⟩) :=
      (Algebra.IsAlgebraic.isAlgebraic (⟨x, hx⟩ : K)).isIntegral.algebraMap
    exact h1.tower_top
  have : Algebra.IsAlgebraic H E := isAlgebraic_adjoin hint
  have : HenselianLocalRing (W.comap (algebraMap H Ω)) :=
    henselianLocalRing_henselizationOver (F := F) W
  have hEh : HenselianLocalRing (W.comap (algebraMap E Ω)) :=
    henselianLocalRing_of_isAlgebraic (E := H) (F := E) W
  have hKE : K ≤ E.restrictScalars F := by
    rw [hEK]
    exact le_sup_right
  have : HenselianLocalRing (W.comap (algebraMap (extendScalars hKE) Ω)) := hEh
  intro x hx
  have hx' : x ∈ E.restrictScalars F := henselizationOver_le (F := K) W (extendScalars hKE) hx
  rwa [hEK] at hx'

/-- **The henselization of an algebraic extension is the compositum** (Volume 3, Section 3.4 of the handbook). Let `Ω` be algebraically closed, let `H` be the henselization of `F` in `Ω` and let `K ⊆ Ω` be an algebraic extension of `F`. Then the henselization of `K` is `H ⊔ K`. -/
theorem restrictScalars_henselizationOver_eq_sup (K : IntermediateField F Ω)
    [Algebra.IsAlgebraic F K] :
    (henselizationOver (F := K) W).restrictScalars F = henselizationOver (F := F) W ⊔ K :=
  le_antisymm (restrictScalars_henselizationOver_le_sup W K)
    (sup_le (henselizationOver_le_restrictScalars W K) (le_restrictScalars_henselizationOver W K))

/-- **The henselization of an algebraic extension is `H(K)`.** Under the hypotheses of `Singularity.restrictScalars_henselizationOver_eq_sup`, the henselization of `K` is the field `H(K)` generated by `K` over `H`. -/
theorem restrictScalars_henselizationOver_eq_adjoin (K : IntermediateField F Ω)
    [Algebra.IsAlgebraic F K] :
    (henselizationOver (F := K) W).restrictScalars F =
      (adjoin (henselizationOver (F := F) W) (K : Set Ω)).restrictScalars F := by
  rw [restrictScalars_adjoin_eq_sup, adjoin_self, restrictScalars_henselizationOver_eq_sup W K]

/-- The degree `[K^h : H]` is the degree `[H(K) : H]`. -/
theorem relfinrank_henselizationOver (K : IntermediateField F Ω) [Algebra.IsAlgebraic F K] :
    (henselizationOver (F := F) W).toSubfield.relfinrank
        ((henselizationOver (F := K) W).restrictScalars F).toSubfield =
      finrank (henselizationOver (F := F) W) (adjoin (henselizationOver (F := F) W) (K : Set Ω)) := by
  rw [restrictScalars_henselizationOver_eq_adjoin W K, restrictScalars_toSubfield,
    ← bot_toSubfield_eq (henselizationOver (F := F) W)]
  exact IntermediateField.relfinrank_bot_left _

/-- If `K/F` is finite, then `H(K)/H` is finite. -/
theorem finiteDimensional_adjoin_henselizationOver (K : IntermediateField F Ω)
    [FiniteDimensional F K] :
    FiniteDimensional (henselizationOver (F := F) W)
      (adjoin (henselizationOver (F := F) W) (K : Set Ω)) := by
  have : Algebra.IsAlgebraic F K := Algebra.IsAlgebraic.of_finite F K
  exact Module.rank_lt_aleph0_iff.1
    ((adjoin_rank_le_of_isAlgebraic_right (henselizationOver (F := F) W) K).trans_lt
      (Module.rank_lt_aleph0 F K))

/-- If `K/F` is finite, then `K^h/H` is finite. -/
theorem relfinrank_henselizationOver_ne_zero (K : IntermediateField F Ω) [FiniteDimensional F K] :
    (henselizationOver (F := F) W).toSubfield.relfinrank
        ((henselizationOver (F := K) W).restrictScalars F).toSubfield ≠ 0 := by
  have : Algebra.IsAlgebraic F K := Algebra.IsAlgebraic.of_finite F K
  have := finiteDimensional_adjoin_henselizationOver W K
  rw [relfinrank_henselizationOver W K]
  exact Module.finrank_pos.ne'

/-- **The degree formula** `[K^h : K_0^h] = e f d` (Volume 3, Definition 3.2.1 of the handbook). Let `Ω` be algebraically closed, let `H` be the henselization of `F` in `Ω` and let `K ⊆ Ω` be a finite extension of `F`. Then `e f d = [H(K) : H]`, where `e` and `f` are the ramification index and the residue degree of `K/F`, and `d` is `Singularity.henselizationDefect`. -/
theorem ramificationIndex_mul_residueDegree_mul_henselizationDefect (K : IntermediateField F Ω)
    [FiniteDimensional F K] :
    (Valuation.ramificationIndex W (⊥ : IntermediateField F Ω).toSubfield K.toSubfield : ℚ) *
        Valuation.residueDegree W (⊥ : IntermediateField F Ω).toSubfield K.toSubfield *
        henselizationDefect W K =
      finrank (henselizationOver (F := F) W) (adjoin (henselizationOver (F := F) W) (K : Set Ω)) := by
  have : Algebra.IsAlgebraic F K := Algebra.IsAlgebraic.of_finite F K
  rw [← ramificationIndex_henselizationOver W K, ← residueDegree_henselizationOver W K,
    ← relfinrank_henselizationOver W K]
  exact Valuation.ramificationIndex_mul_residueDegree_mul_defect
    (fun _ hx => henselizationOver_le_restrictScalars W K hx)
    (relfinrank_henselizationOver_ne_zero W K)

/-- **The defect is at least `1`.** For a finite extension `K/F`, `Singularity.henselizationDefect W K ≥ 1`. -/
theorem one_le_henselizationDefect (K : IntermediateField F Ω) [FiniteDimensional F K] :
    1 ≤ henselizationDefect W K :=
  Valuation.one_le_defect (fun _ hx => henselizationOver_le_restrictScalars W K hx)
    (relfinrank_henselizationOver_ne_zero W K)

/-- **`e = d = 1` in terms of degrees.** For a finite extension `K/F`, the degree `[H(K) : H]` is the residue degree `f` of `K/F` if and only if `e = 1` and `d = 1`. -/
theorem finrank_adjoin_henselizationOver_eq_residueDegree_iff (K : IntermediateField F Ω)
    [FiniteDimensional F K] :
    finrank (henselizationOver (F := F) W) (adjoin (henselizationOver (F := F) W) (K : Set Ω)) =
        Valuation.residueDegree W (⊥ : IntermediateField F Ω).toSubfield K.toSubfield ↔
      Valuation.ramificationIndex W (⊥ : IntermediateField F Ω).toSubfield K.toSubfield = 1 ∧
        henselizationDefect W K = 1 := by
  have h := ramificationIndex_mul_residueDegree_mul_henselizationDefect W K
  have hfin : (⊥ : IntermediateField F Ω).toSubfield.relfinrank K.toSubfield ≠ 0 := by
    have hbot : IntermediateField.relfinrank ⊥ K = finrank F K :=
      IntermediateField.relfinrank_bot_left K
    change IntermediateField.relfinrank ⊥ K ≠ 0
    rw [hbot]
    exact Module.finrank_pos.ne'
  have hbK : (⊥ : IntermediateField F Ω).toSubfield ≤ K.toSubfield := fun _ hx =>
    (bot_le : (⊥ : IntermediateField F Ω) ≤ K) hx
  have he1 : (1 : ℚ) ≤ Valuation.ramificationIndex W (⊥ : IntermediateField F Ω).toSubfield
      K.toSubfield := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Valuation.ramificationIndex_ne_zero hbK hfin)
  have hf0 : (Valuation.residueDegree W (⊥ : IntermediateField F Ω).toSubfield K.toSubfield : ℚ) ≠
      0 := Nat.cast_ne_zero.2 (Valuation.residueDegree_ne_zero hbK hfin)
  have hd1 := one_le_henselizationDefect W K
  constructor
  · intro hn
    rw [hn] at h
    have hed : (Valuation.ramificationIndex W (⊥ : IntermediateField F Ω).toSubfield
        K.toSubfield : ℚ) * henselizationDefect W K = 1 := by
      refine mul_right_cancel₀ hf0 ?_
      rw [one_mul]
      calc _ = (Valuation.ramificationIndex W (⊥ : IntermediateField F Ω).toSubfield
            K.toSubfield : ℚ) *
            Valuation.residueDegree W (⊥ : IntermediateField F Ω).toSubfield K.toSubfield *
            henselizationDefect W K := by ring
        _ = _ := h
    have hle : (Valuation.ramificationIndex W (⊥ : IntermediateField F Ω).toSubfield
        K.toSubfield : ℚ) ≤ 1 :=
      calc _ = (Valuation.ramificationIndex W (⊥ : IntermediateField F Ω).toSubfield
            K.toSubfield : ℚ) * 1 := (mul_one _).symm
        _ ≤ (Valuation.ramificationIndex W (⊥ : IntermediateField F Ω).toSubfield
            K.toSubfield : ℚ) * henselizationDefect W K :=
          mul_le_mul_of_nonneg_left hd1 (Nat.cast_nonneg _)
        _ = 1 := hed
    have he : (Valuation.ramificationIndex W (⊥ : IntermediateField F Ω).toSubfield
        K.toSubfield : ℚ) = 1 := le_antisymm hle he1
    refine ⟨by exact_mod_cast he, ?_⟩
    rw [he, one_mul] at hed
    exact hed
  · rintro ⟨he, hd⟩
    rw [he, hd, Nat.cast_one, one_mul, mul_one] at h
    exact_mod_cast h.symm

end Compositum

section Residue

variable {Ω : Type*} [Field Ω] (W : ValuationSubring Ω) (B : Type*) [Field B] [Algebra B Ω]

/-- The inclusion `W ∩ B → W`, for the valuation ring of the restriction to `B` of the valuation of `W`. -/
noncomputable def comapValuationSubringHom :
    (W.valuation.comap (algebraMap B Ω)).valuationSubring →+* W :=
  ((algebraMap B Ω).comp (W.valuation.comap (algebraMap B Ω)).valuationSubring.subtype).codRestrict
    W fun x => by
      have hx : W.valuation (algebraMap B Ω x) ≤ 1 := x.2
      exact (W.valuation_le_one_iff _).1 hx

/-- The map `W ∩ B → W` is a local homomorphism: an element of `W ∩ B` that is a unit of `W` is a unit of `W ∩ B`. -/
instance isLocalHom_comapValuationSubringHom : IsLocalHom (comapValuationSubringHom W B) := by
  refine ⟨fun x hx => ?_⟩
  have hx1 : W.valuation (algebraMap B Ω (x : B)) = 1 :=
    (ValuationSubring.valuation_eq_one_iff W _).mp hx
  have hx0 : (x : B) ≠ 0 := by
    intro h0
    rw [h0, map_zero, map_zero] at hx1
    exact zero_ne_one hx1
  have hinv : (x : B)⁻¹ ∈ (W.valuation.comap (algebraMap B Ω)).valuationSubring := by
    change W.valuation (algebraMap B Ω (x : B)⁻¹) ≤ 1
    simp only [map_inv₀, hx1, inv_one, le_refl]
  exact ⟨⟨x, ⟨_, hinv⟩, Subtype.ext (mul_inv_cancel₀ hx0), Subtype.ext (inv_mul_cancel₀ hx0)⟩,
    rfl⟩

/-- The map of residue fields `κ(W ∩ B) → κ(W)`, for the valuation ring of the restriction to `B` of the valuation of `W`. -/
noncomputable def comapResidueFieldMap :
    ResidueField (W.valuation.comap (algebraMap B Ω)).valuationSubring →+* ResidueField W :=
  ResidueField.map (comapValuationSubringHom W B)

theorem comapResidueFieldMap_residue (a : (W.valuation.comap (algebraMap B Ω)).valuationSubring) :
    comapResidueFieldMap W B (residue _ a) = residue W (comapValuationSubringHom W B a) :=
  ResidueField.map_residue _ a

variable {W B} in
/-- **The image of the residue field.** If the subfield `S` of `Ω` is the image of `B`, then the residue subfield `κ_S` of `S` is the image of the residue field of `W ∩ B`. -/
theorem mem_residueSubfield_iff_exists_comapResidueFieldMap {S : Subfield Ω}
    (hS : ∀ x, x ∈ S ↔ ∃ b, algebraMap B Ω b = x) {r : ResidueField W} :
    r ∈ UnionLevels.residueSubfield W S ↔ ∃ y, comapResidueFieldMap W B y = r := by
  rw [Valuation.mem_residueSubfield_iff]
  constructor
  · rintro ⟨x, hxS, rfl⟩
    obtain ⟨b, hb⟩ := (hS x).1 hxS
    have hbW : b ∈ (W.valuation.comap (algebraMap B Ω)).valuationSubring := by
      change W.valuation (algebraMap B Ω b) ≤ 1
      rw [hb]
      exact (W.valuation_le_one_iff _).2 x.2
    refine ⟨residue _ ⟨b, hbW⟩, ?_⟩
    rw [comapResidueFieldMap_residue]
    congr 1
    exact Subtype.ext hb
  · rintro ⟨y, rfl⟩
    obtain ⟨a, rfl⟩ := residue_surjective y
    exact ⟨comapValuationSubringHom W B a, (hS _).2 ⟨(a : B), rfl⟩,
      (comapResidueFieldMap_residue W B a).symm⟩

end Residue

section ResidueDegree

variable {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω] (W : ValuationSubring Ω)

/-- **The residue degree is the degree of the residue extension.** For an intermediate field `K` of `Ω/F`, the residue degree `f` of `K/F` is the degree of the residue field of `W ∩ K` over the residue field of `W ∩ F`. -/
theorem finrank_residueField_eq_residueDegree (K : IntermediateField F Ω) :
    finrank (ResidueField (W.valuation.comap (algebraMap F Ω)).valuationSubring)
        (ResidueField (W.valuation.comap (algebraMap K Ω)).valuationSubring) =
      Valuation.residueDegree W (⊥ : IntermediateField F Ω).toSubfield K.toSubfield := by
  have hF : ∀ x, x ∈ (⊥ : IntermediateField F Ω).toSubfield ↔ ∃ b, algebraMap F Ω b = x :=
    fun _ => IntermediateField.mem_bot.trans Set.mem_range
  have hK : ∀ x, x ∈ K.toSubfield ↔ ∃ b : K, algebraMap K Ω b = x := fun x =>
    ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, fun ⟨b, hb⟩ => by rw [← hb]; exact b.2⟩
  have hle : UnionLevels.residueSubfield W (⊥ : IntermediateField F Ω).toSubfield ≤
      UnionLevels.residueSubfield W K.toSubfield :=
    Valuation.residueSubfield_mono fun _ hx => (bot_le : (⊥ : IntermediateField F Ω) ≤ K) hx
  let i := RingEquiv.ofBijective ((comapResidueFieldMap W F).codRestrict
      (UnionLevels.residueSubfield W (⊥ : IntermediateField F Ω).toSubfield)
      fun y => (mem_residueSubfield_iff_exists_comapResidueFieldMap hF).2 ⟨y, rfl⟩)
    ⟨fun _ _ h => (comapResidueFieldMap W F).injective (congrArg Subtype.val h), fun r => by
      obtain ⟨y, hy⟩ := (mem_residueSubfield_iff_exists_comapResidueFieldMap hF).1 r.2
      exact ⟨y, Subtype.ext hy⟩⟩
  let j := RingEquiv.ofBijective ((comapResidueFieldMap W K).codRestrict
      (Subfield.extendScalars hle)
      fun y => (mem_residueSubfield_iff_exists_comapResidueFieldMap hK).2 ⟨y, rfl⟩)
    ⟨fun _ _ h => (comapResidueFieldMap W K).injective (congrArg Subtype.val h), fun r => by
      obtain ⟨y, hy⟩ := (mem_residueSubfield_iff_exists_comapResidueFieldMap hK).1 r.2
      exact ⟨y, Subtype.ext hy⟩⟩
  rw [Valuation.residueDegree, Subfield.relfinrank_eq_finrank_of_le hle]
  refine Algebra.finrank_eq_of_equiv_equiv i j (RingHom.ext fun y => Subtype.ext ?_)
  obtain ⟨a, rfl⟩ := residue_surjective y
  change comapResidueFieldMap W F (residue _ a) =
    comapResidueFieldMap W K (algebraMap _ _ (residue _ a))
  rw [ResidueField.algebraMap_residue, comapResidueFieldMap_residue, comapResidueFieldMap_residue]
  congr 1
  exact Subtype.ext (IsScalarTower.algebraMap_apply F K Ω (a : F))

end ResidueDegree

section EtaleLemma

variable {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω] [IsAlgClosed Ω] (W : ValuationSubring Ω)

/-- If `e = 1` and `d = 1`, then `[H(K) : H]` is the degree of the residue extension of `W ∩ K` over `W ∩ F`. -/
theorem finrank_adjoin_henselizationOver_eq_finrank_residueField (K : IntermediateField F Ω)
    [FiniteDimensional F K]
    (he : Valuation.ramificationIndex W (⊥ : IntermediateField F Ω).toSubfield K.toSubfield = 1)
    (hd : henselizationDefect W K = 1) :
    finrank (henselizationOver (F := F) W) (adjoin (henselizationOver (F := F) W) (K : Set Ω)) =
      finrank (ResidueField (W.valuation.comap (algebraMap F Ω)).valuationSubring)
        (ResidueField (W.valuation.comap (algebraMap K Ω)).valuationSubring) := by
  rw [(finrank_adjoin_henselizationOver_eq_residueDegree_iff W K).2 ⟨he, hd⟩,
    finrank_residueField_eq_residueDegree]

/-- **The étale lemma** (Volume 5, Lemma 1.3.3 of the handbook, second part). Let `Ω` be algebraically closed, let `W` be a valuation subring of `Ω`, and let `K ⊆ Ω` be a finite extension of `F`. Assume that `e = 1`, that the defect `d` of `K/F` is `1` (`Singularity.henselizationDefect`), and that the residue extension of `W ∩ K` over `W ∩ F` is separable. Then there is an element `z ∈ K ∩ W` with `F(z) = K`, such that the coefficients of the minimal polynomial `P` of `z` over `F` lie in `W` and `P'(z)` is a unit of `W`. -/
theorem exists_etaleGenerator_of_ramificationIndex_eq_one_of_henselizationDefect_eq_one
    (K : IntermediateField F Ω) [FiniteDimensional F K]
    [Algebra.IsSeparable (ResidueField (W.valuation.comap (algebraMap F Ω)).valuationSubring)
      (ResidueField (W.valuation.comap (algebraMap K Ω)).valuationSubring)]
    (he : Valuation.ramificationIndex W (⊥ : IntermediateField F Ω).toSubfield K.toSubfield = 1)
    (hd : henselizationDefect W K = 1) :
    ∃ z ∈ K, z ∈ W ∧ F⟮z⟯ = K ∧ (∀ i, algebraMap F Ω ((minpoly F z).coeff i) ∈ W) ∧
      W.valuation (Polynomial.aeval z (Polynomial.derivative (minpoly F z))) = 1 :=
  exists_etaleGenerator_of_finrank_adjoin_henselizationOver_le W K
    (finrank_adjoin_henselizationOver_eq_finrank_residueField W K he hd).le

end EtaleLemma

section Uniformization

attribute [local instance] isScalarTower_intermediateField

variable {k F Ω : Type*} [Field k] [Field F] [Field Ω] [Algebra k F] [Algebra k Ω] [Algebra F Ω]
  [IsScalarTower k F Ω] [IsAlgClosed Ω]

/-- **Local uniformization goes up along the étale lemma** (Volume 5, Lemma 1.3.3 of the handbook). Under the hypotheses of `Singularity.exists_etaleGenerator_of_ramificationIndex_eq_one_of_henselizationDefect_eq_one`, if `W ∩ F` has local uniformization over `k`, then `W ∩ K` has local uniformization over `k`. -/
theorem hasLocalUniformization_of_ramificationIndex_eq_one_of_henselizationDefect_eq_one
    (W : ValuationSubring Ω) (K : IntermediateField F Ω) [FiniteDimensional F K]
    [Algebra.IsSeparable (ResidueField (W.valuation.comap (algebraMap F Ω)).valuationSubring)
      (ResidueField (W.valuation.comap (algebraMap K Ω)).valuationSubring)]
    (he : Valuation.ramificationIndex W (⊥ : IntermediateField F Ω).toSubfield K.toSubfield = 1)
    (hd : henselizationDefect W K = 1)
    (h : HasLocalUniformization k (W.comap (algebraMap F Ω))) :
    HasLocalUniformization k (W.comap (algebraMap K Ω)) :=
  hasLocalUniformization_of_finrank_adjoin_henselizationOver_le W K
    (finrank_adjoin_henselizationOver_eq_finrank_residueField W K he hd).le h

end Uniformization

end Singularity
