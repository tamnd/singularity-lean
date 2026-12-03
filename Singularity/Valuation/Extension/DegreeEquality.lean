/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.Extension.HenselizationCompositum
import Singularity.Valuation.Extension.FundamentalInequalityGeneral

/-!
# The degree equality `[Kv : K_0v_0] = [K : K_0]`

Volume 5, Proposition 2.2.7 of the handbook gives local uniformization of `v` when the residue extension `Kv/K_0v_0` is separable of degree `[K : K_0]`. The remark after it says when this degree equality holds: with `e = 1`, it holds exactly when the defect `d` is `1` and `v` is the only extension of `v_0` to `K`. This file proves that remark (Volume 5, Proposition 2.2.9). It uses the fundamental inequality for several extensions (Volume 3, Theorem 3.1.2), the henselization (Volume 3, Section 3.4) and the degree formula `[K^h : K_0^h] = e f d` (Volume 3, Proposition 3.4.14).

Let `Ω` be an algebraically closed field with a valuation subring `W`, let `F ⊆ Ω` be a field, and let `K ⊆ Ω` be a finite extension of `F`. Let `H = Singularity.henselizationOver W` be the henselization of `F` in `Ω`. Let `n = [K : F]`, and let `e`, `f` and `d` be the ramification index, the residue degree and the defect of `K/F` (`Singularity.henselizationDefect`).

1. `[H(K) : H] ≤ n`, because `H(K)` is generated over `H` by `K`.
2. `f ≤ [H(K) : H]`, because `[H(K) : H] = e f d` with `e ≥ 1` and `d ≥ 1`.
3. So `n = f` holds if and only if `e = 1`, `d = 1` and `[H(K) : H] = n`.
4. If `n = f`, then `W ∩ K` is the only valuation ring of `K` over `W ∩ F`. If there is a second one `V'`, the fundamental inequality for the two rings gives `f + f' ≤ n` with `f' ≥ 1`.

The degree `[H(K) : H]` is the degree of the henselization `K^h = H(K)` of `K` over the henselization of `F`. The equality `[H(K) : H] = n` says that `K` and `H` are linearly disjoint over `F`.

## Main results

* `Singularity.ValuationSubring.finrank_add_finrank_le_finrank`: the fundamental inequality for two distinct extensions (Volume 3, Theorem 3.1.2 with `g = 2`).
* `Singularity.ValuationSubring.eq_of_comap_eq_of_finrank_eq`: if one extension has the residue degree `n`, then it is the only extension.
* `Singularity.finrank_adjoin_henselizationOver_le_finrank`: `[H(K) : H] ≤ [K : F]`.
* `Singularity.residueDegree_le_finrank_adjoin_henselizationOver`: `f ≤ [H(K) : H]`.
* `Singularity.finrank_eq_residueDegree_iff`: `[K : F] = f` if and only if `e = 1`, `d = 1` and `[H(K) : H] = [K : F]`.
* `Singularity.finrank_residueField_eq_finrank`: the degree equality `[Kv : K_0v_0] = [K : K_0]` from `e = 1`, `d = 1` and `[H(K) : H] = [K : F]` (Volume 5, Proposition 2.2.9).
* `Singularity.finrank_residueField_eq_finrank_iff`: the same statement as an equivalence, with the residue fields of `W ∩ F` and `W ∩ K`.
* `Singularity.eq_comap_of_finrank_residueField_eq_finrank`: if `[Kv : K_0v_0] = [K : K_0]`, then `W ∩ K` is the only extension of `W ∩ F` to `K`.

The form of Volume 5, Lemma 1.3.3 with `e = 1` and `d = 1` is `Singularity.exists_etaleGenerator_of_ramificationIndex_eq_one_of_henselizationDefect_eq_one` of `Singularity.Valuation.Extension.HenselizationCompositum`. It does not need the hypothesis `[H(K) : H] = [K : F]`.

## What is not proved

* The defect input. The hypothesis `d = 1` of `Singularity.finrank_residueField_eq_finrank` is an explicit hypothesis, not an axiom. For the extension `K/K_0` of an Abhyankar valuation it is the stability theorem of Kuhlmann ([Kuh10, Theorem 1.1], Volume 5, Theorem 2.2.2), and in residue characteristic `0` it is Ostrowski's theorem (Volume 3, Theorem 3.1.4). Mathlib has neither the pseudo-Cauchy sequences of Kaplansky nor the ramification groups of general valuations, so neither theorem is in the library.
* The step from "`W ∩ K` is the only extension of `W ∩ F`" to `[H(K) : H] = [K : F]`. It needs the decomposition `K ⊗_F H ≅ ∏ K_i^h` over the extensions `W_i` of `W ∩ F` to `K`. So the theorem takes `[H(K) : H] = [K : F]` as a hypothesis. The converse direction, from the degree equality to the uniqueness of the extension, is proved.
* The degree equality does not hold for each Abhyankar valuation and each choice of `K_0`: the extension of `v_0` to `K` need not be unique. The proof of Volume 5, Theorem 2.2.1 uses the étale lemma with `e = d = 1` instead.
* Local uniformization in characteristic `p` in dimension 4 or more is open. This file does not prove it.

## References

* [EP05] A. J. Engler and A. Prestel, *Valued Fields*, Springer (2005), Theorem 3.3.4 and Sections 5.2 and 5.3.
* [KK05] H. Knaf and F.-V. Kuhlmann, *Abhyankar places admit local uniformization in any characteristic*, Ann. Sci. École Norm. Sup. 38 (2005), Section 4.
* [Kuh10] F.-V. Kuhlmann, *Elimination of ramification I: the generalized stability theorem*, Trans. Amer. Math. Soc. 362 (2010), Theorem 1.1.
-/

universe u w

open IntermediateField IsLocalRing Module

namespace Singularity

section TwoExtensions

variable {K : Type u} {L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]

/-- **The fundamental inequality for two extensions** (Volume 3, Theorem 3.1.2 of the handbook with `g = 2`). Let `V ≠ V'` be valuation rings of a finite extension `L/K` with the same intersection with `K`. Let `E` and `E'` be fields with maps to the residue fields of `V` and `V'` whose images contain the residues of the elements of `K`. Then the sum of the degrees of the residue fields of `V` and `V'` over `E` and `E'` is at most `[L : K]`. -/
theorem ValuationSubring.finrank_add_finrank_le_finrank {V V' : ValuationSubring L} (hne : V ≠ V')
    (hc : V'.comap (algebraMap K L) = V.comap (algebraMap K L)) {E E' : Type w} [Field E]
    [Field E'] [Algebra E (ResidueField V)] [Algebra E' (ResidueField V')]
    (hE : ∀ (c : K) (hc : algebraMap K L c ∈ V),
      ∃ r : E, algebraMap E (ResidueField V) r = residue V ⟨algebraMap K L c, hc⟩)
    (hE' : ∀ (c : K) (hc : algebraMap K L c ∈ V'),
      ∃ r : E', algebraMap E' (ResidueField V') r = residue V' ⟨algebraMap K L c, hc⟩) :
    finrank E (ResidueField V) + finrank E' (ResidueField V') ≤ finrank K L := by
  letI iF : ∀ b : Bool, Field (cond b E' E) := fun b =>
    match b with
    | true => inferInstanceAs (Field E')
    | false => inferInstanceAs (Field E)
  letI iA : ∀ b : Bool, Algebra (cond b E' E) (ResidueField (cond b V' V)) := fun b =>
    match b with
    | true => inferInstanceAs (Algebra E' (ResidueField V'))
    | false => inferInstanceAs (Algebra E (ResidueField V))
  have hinj : Function.Injective fun b : Bool => cond b V' V := by
    intro a b hab
    cases a <;> cases b
    · rfl
    · exact absurd hab hne
    · exact absurd hab.symm hne
    · rfl
  have h0 : ∀ i : Bool, (cond i V' V).comap (algebraMap K L) = V.comap (algebraMap K L) := by
    intro i
    cases i
    · rfl
    · exact hc
  have hcb : ∀ i l : Bool,
      (cond i V' V).comap (algebraMap K L) = (cond l V' V).comap (algebraMap K L) :=
    fun i l => (h0 i).trans (h0 l).symm
  have hF : ∀ (l : Bool) (c : K) (hc : algebraMap K L c ∈ cond l V' V),
      ∃ r : cond l E' E, algebraMap (cond l E' E) (ResidueField (cond l V' V)) r =
        residue (cond l V' V) ⟨algebraMap K L c, hc⟩ := by
    intro l
    cases l
    · exact hE
    · exact hE'
  have h := ValuationSubring.sum_card_quotient_mul_finrank_residueField_le_finrank_of_injective
    (fun b : Bool => cond b V' V) hinj hcb (fun _ => ⊤) (fun _ _ _ _ => Subgroup.mem_top _) hF
  have h1 : ∀ l : Bool,
      Nat.card ((cond l V' V).ValueGroupˣ ⧸ (⊤ : Subgroup (cond l V' V).ValueGroupˣ)) = 1 :=
    fun _ => Subgroup.index_top
  have hV : Nat.card (V.ValueGroupˣ ⧸ (⊤ : Subgroup V.ValueGroupˣ)) = 1 := Subgroup.index_top
  have hV' : Nat.card (V'.ValueGroupˣ ⧸ (⊤ : Subgroup V'.ValueGroupˣ)) = 1 := Subgroup.index_top
  simp only [Fintype.sum_bool, h1, hV, hV', cond_true, cond_false, one_mul] at h
  rw [add_comm]
  exact h

/-- **One extension with the full residue degree is the only one** (Volume 3, Theorem 3.1.2 of the handbook). Let `V` be a valuation ring of a finite extension `L/K`, and let `E` be a field with a map to the residue field of `V` whose image contains the residues of the elements of `K`. If the residue field of `V` has degree `[L : K]` over `E`, then `V` is the only valuation ring of `L` with the intersection `V ∩ K`. -/
theorem ValuationSubring.eq_of_comap_eq_of_finrank_eq {V V' : ValuationSubring L}
    (hc : V'.comap (algebraMap K L) = V.comap (algebraMap K L)) {E : Type u} [Field E]
    [Algebra E (ResidueField V)]
    (hE : ∀ (c : K) (hc : algebraMap K L c ∈ V),
      ∃ r : E, algebraMap E (ResidueField V) r = residue V ⟨algebraMap K L c, hc⟩)
    (hf : finrank E (ResidueField V) = finrank K L) :
    V' = V := by
  by_contra hne
  letI := ValuationSubring.residueFieldComapAlgebra (K := K) V'
  have hE' := ValuationSubring.exists_residueFieldComapMap_eq K V'
  have h := ValuationSubring.finrank_add_finrank_le_finrank (Ne.symm hne) hc hE hE'
  have : FiniteDimensional (ResidueField (V'.comap (algebraMap K L))) (ResidueField V') :=
    finiteDimensional_residueField_of_finiteDimensional V' hE'
  have hpos : 0 < finrank (ResidueField (V'.comap (algebraMap K L))) (ResidueField V') :=
    Module.finrank_pos
  omega

end TwoExtensions

section Degree

variable {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω] [IsAlgClosed Ω] (W : ValuationSubring Ω)

omit [IsAlgClosed Ω] in
/-- **The henselization does not raise the degree.** For a finite extension `K/F` in `Ω`, `[H(K) : H] ≤ [K : F]`, where `H` is the henselization of `F`. -/
theorem finrank_adjoin_henselizationOver_le_finrank (K : IntermediateField F Ω)
    [FiniteDimensional F K] :
    finrank (henselizationOver (F := F) W) (adjoin (henselizationOver (F := F) W) (K : Set Ω)) ≤
      finrank F K := by
  have : Algebra.IsAlgebraic F K := Algebra.IsAlgebraic.of_finite F K
  refine Module.finrank_le_of_rank_le ?_
  rw [Module.finrank_eq_rank]
  exact adjoin_rank_le_of_isAlgebraic_right (henselizationOver (F := F) W) K

/-- **The residue degree is at most the degree of the henselization.** For a finite extension `K/F` in `Ω`, `f ≤ [H(K) : H]`, because `[H(K) : H] = e f d` with `e ≥ 1` and `d ≥ 1`. -/
theorem residueDegree_le_finrank_adjoin_henselizationOver (K : IntermediateField F Ω)
    [FiniteDimensional F K] :
    Valuation.residueDegree W (⊥ : IntermediateField F Ω).toSubfield K.toSubfield ≤
      finrank (henselizationOver (F := F) W)
        (adjoin (henselizationOver (F := F) W) (K : Set Ω)) := by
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
  have hd1 := one_le_henselizationDefect W K
  have hf0 : (0 : ℚ) ≤
      Valuation.residueDegree W (⊥ : IntermediateField F Ω).toSubfield K.toSubfield :=
    Nat.cast_nonneg _
  have hle : (Valuation.residueDegree W (⊥ : IntermediateField F Ω).toSubfield K.toSubfield : ℚ) ≤
      (finrank (henselizationOver (F := F) W)
        (adjoin (henselizationOver (F := F) W) (K : Set Ω)) : ℚ) := by
    rw [← ramificationIndex_mul_residueDegree_mul_henselizationDefect W K]
    calc (Valuation.residueDegree W (⊥ : IntermediateField F Ω).toSubfield K.toSubfield : ℚ)
        = 1 * (Valuation.residueDegree W (⊥ : IntermediateField F Ω).toSubfield
            K.toSubfield : ℚ) * 1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg' (mul_le_mul_of_nonneg_right he1 hf0) hd1 zero_le_one
          (mul_nonneg (Nat.cast_nonneg _) hf0)
  exact_mod_cast hle

/-- **The degree equals the residue degree exactly when `e = d = 1` and the henselization keeps the degree** (Volume 5, Proposition 2.2.9 of the handbook, in the form with `f`). For a finite extension `K/F` in `Ω`, `[K : F] = f` if and only if `e = 1`, `d = 1` and `[H(K) : H] = [K : F]`. -/
theorem finrank_eq_residueDegree_iff (K : IntermediateField F Ω) [FiniteDimensional F K] :
    finrank F K = Valuation.residueDegree W (⊥ : IntermediateField F Ω).toSubfield K.toSubfield ↔
      (Valuation.ramificationIndex W (⊥ : IntermediateField F Ω).toSubfield K.toSubfield = 1 ∧
          henselizationDefect W K = 1) ∧
        finrank (henselizationOver (F := F) W)
          (adjoin (henselizationOver (F := F) W) (K : Set Ω)) = finrank F K := by
  constructor
  · intro h
    have h1 := finrank_adjoin_henselizationOver_le_finrank W K
    have h2 := residueDegree_le_finrank_adjoin_henselizationOver W K
    have h3 : finrank (henselizationOver (F := F) W)
        (adjoin (henselizationOver (F := F) W) (K : Set Ω)) =
          Valuation.residueDegree W (⊥ : IntermediateField F Ω).toSubfield K.toSubfield := by
      omega
    exact ⟨(finrank_adjoin_henselizationOver_eq_residueDegree_iff W K).1 h3, by omega⟩
  · rintro ⟨hed, hg⟩
    rw [← hg]
    exact (finrank_adjoin_henselizationOver_eq_residueDegree_iff W K).2 hed

/-- **The degree equality** `[Kv : K_0v_0] = [K : K_0]` (Volume 5, Proposition 2.2.9 of the handbook). Let `Ω` be algebraically closed, let `W` be a valuation subring of `Ω`, and let `K ⊆ Ω` be a finite extension of `F`. Assume that `e = 1`, that the defect `d` of `K/F` is `1` (`Singularity.henselizationDefect`), and that `[H(K) : H] = [K : F]` for the henselization `H` of `F`. Then the residue field of `W ∩ K` has degree `[K : F]` over the residue field of `W ∩ F`. The hypothesis `d = 1` is the defectless input of the stability theorem of Kuhlmann, which is not in the library. -/
theorem finrank_residueField_eq_finrank (K : IntermediateField F Ω) [FiniteDimensional F K]
    (he : Valuation.ramificationIndex W (⊥ : IntermediateField F Ω).toSubfield K.toSubfield = 1)
    (hd : henselizationDefect W K = 1)
    (hg : finrank (henselizationOver (F := F) W)
      (adjoin (henselizationOver (F := F) W) (K : Set Ω)) = finrank F K) :
    finrank (ResidueField (W.valuation.comap (algebraMap F Ω)).valuationSubring)
        (ResidueField (W.valuation.comap (algebraMap K Ω)).valuationSubring) =
      finrank F K := by
  rw [finrank_residueField_eq_residueDegree]
  exact ((finrank_eq_residueDegree_iff W K).2 ⟨⟨he, hd⟩, hg⟩).symm

/-- **The degree equality as an equivalence** (Volume 5, Proposition 2.2.9 of the handbook). For a finite extension `K/F` in `Ω`, the residue field of `W ∩ K` has degree `[K : F]` over the residue field of `W ∩ F` if and only if `e = 1`, `d = 1` and `[H(K) : H] = [K : F]`. -/
theorem finrank_residueField_eq_finrank_iff (K : IntermediateField F Ω) [FiniteDimensional F K] :
    finrank (ResidueField (W.valuation.comap (algebraMap F Ω)).valuationSubring)
        (ResidueField (W.valuation.comap (algebraMap K Ω)).valuationSubring) = finrank F K ↔
      (Valuation.ramificationIndex W (⊥ : IntermediateField F Ω).toSubfield K.toSubfield = 1 ∧
          henselizationDefect W K = 1) ∧
        finrank (henselizationOver (F := F) W)
          (adjoin (henselizationOver (F := F) W) (K : Set Ω)) = finrank F K := by
  rw [finrank_residueField_eq_residueDegree]
  exact eq_comm.trans (finrank_eq_residueDegree_iff W K)

omit [IsAlgClosed Ω] in
/-- **The degree equality gives a unique extension** (Volume 5, Proposition 2.2.9 of the handbook, from Volume 3, Theorem 3.1.2). For a finite extension `K/F` in `Ω`, if the residue field of `W ∩ K` has degree `[K : F]` over the residue field of `W ∩ F`, then `W ∩ K` is the only valuation ring of `K` over `W ∩ F`. -/
theorem eq_comap_of_finrank_residueField_eq_finrank (K : IntermediateField F Ω)
    [FiniteDimensional F K]
    (hf : finrank (ResidueField (W.valuation.comap (algebraMap F Ω)).valuationSubring)
      (ResidueField (W.valuation.comap (algebraMap K Ω)).valuationSubring) = finrank F K)
    {V' : ValuationSubring K}
    (hV' : V'.comap (algebraMap F K) =
      (W.valuation.comap (algebraMap K Ω)).valuationSubring.comap (algebraMap F K)) :
    V' = (W.valuation.comap (algebraMap K Ω)).valuationSubring := by
  refine ValuationSubring.eq_of_comap_eq_of_finrank_eq
    (E := ResidueField (W.valuation.comap (algebraMap F Ω)).valuationSubring) hV'
    (fun c hc => ?_) hf
  have hc' : c ∈ (W.valuation.comap (algebraMap F Ω)).valuationSubring :=
    (_root_.Valuation.HasExtension.val_map_le_one_iff (W.valuation.comap (algebraMap F Ω))
      (W.valuation.comap (algebraMap K Ω)) c).1 hc
  exact ⟨residue _ ⟨c, hc'⟩,
    (_root_.Valuation.HasExtension.algebraMap_residue_eq_residue_algebraMap _ _ _).trans
      (congrArg (residue _) (Subtype.ext rfl))⟩

end Degree

end Singularity
