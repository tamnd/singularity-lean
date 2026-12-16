/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Singularity.Charts.HahnModel
import Singularity.Charts.Large
import Singularity.Monomialization.Valuation.KaplanskyExtension
import Singularity.Monomialization.Valuation.KaplanskyUnique

/-!
# The model is large: Step 4 of Theorem 5.2.5(b)

Step 4 of the proof of Theorem 5.2.5(b) of Volume 10 of the handbook, which Proposition 20.2.4(a) uses. After Steps 1 to 3 (`Singularity/Charts/Correction.lean` and `Singularity/Charts/LargeModel.lean`) the subfield `E` of `Ω = κ((t^ℝ))` has value group `ℝ` and residue field `κ`, and so has its image under the isometric embedding `σ`. Then `Ω` is a maximal immediate extension of `E` in two ways, through the inclusion and through `σ`, and Kaplansky's uniqueness theorem (Theorem 5.2.4) gives an automorphism `g` of `Ω` with `g|_E = σ`. Since `E` has all values of `Ω`, the automorphism `g` is isometric.

## Main results

* `Charts.isImmediate_absVal`: `Ω` is an immediate extension of a field `R ⊆ Ω` with all values and all residues of `Ω`.
* `Charts.satisfiesHypothesisA_comap`: such a field satisfies hypothesis A (Definition 5.2.1) when `κ` is algebraically closed.
* `Charts.isMaximalImmediateExtension_absVal`: `Ω` is a maximal immediate extension of such a field.
* `Charts.exists_isIsometric_of_kaplanskyUniqueness`: Step 4, an isometric automorphism of `Ω` that extends `σ`.

## The choices

The field `R` of the first three results is any field with a ring map into `Ω`, given as an algebra, so that the two embeddings of `E` are two algebra structures on `Ω`. Its values and residues are those of the map, which need not fix `k`.

Characteristic `p` is the standing convention: Kaplansky's theorem is stated for fields of characteristic `p` (`Monomialization.kaplanskyUniqueness`), and the hypothesis is `CharP κ p`. The book derives hypothesis A from `F₅` being algebraically closed. Here it is derived from what Step 4 already uses: the value group of `E` is `ℝ`, which is divisible, and its residue field is `κ`, which is algebraically closed.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Polynomial IsLocalRing

universe u

namespace Singularity.Charts

open Monomialization

variable {κ : Type u} [Field κ] {R : Type u} [Field R] [Algebra R (HahnSeries ℝ κ)]

/-- `Ω` is an immediate extension of a field `R` with a map into `Ω` (Volume 10, Step 4 of the proof of Theorem 5.2.5(b)), when the values of `R` are all values of `Ω` and its residues are all of `κ`. For `y ≠ 0` choose `a ∈ R` with `|a| = |y|` and `e ∈ R` with the residue of `y / a`; then `|y - a e| < |y|`. -/
theorem isImmediate_absVal
    (hval : ∀ x : HahnSeries ℝ κ, x ≠ 0 →
      ∃ a : R, absVal (algebraMap R (HahnSeries ℝ κ) a) = absVal x)
    (hres : ∀ c : κ, ∃ e : R, absVal (algebraMap R (HahnSeries ℝ κ) e) ≤ 1 ∧
      residue (algebraMap R (HahnSeries ℝ κ) e) = c) :
    IsImmediate R (absVal (κ := κ)).valuationSubring := by
  refine isImmediate_iff.2 fun y hy => ?_
  obtain ⟨a, ha⟩ := hval y hy
  have ha0 : algebraMap R (HahnSeries ℝ κ) a ≠ 0 := by
    intro h
    rw [h, map_zero] at ha
    exact hy ((Valuation.zero_iff _).1 ha.symm)
  have hu : absVal (y / algebraMap R (HahnSeries ℝ κ) a) = 1 := by
    rw [map_div₀, ha, div_self ((Valuation.ne_zero_iff _).2 hy)]
  obtain ⟨e, he1, he⟩ := hres (residue (y / algebraMap R (HahnSeries ℝ κ) a))
  have h1 : absVal (y / algebraMap R (HahnSeries ℝ κ) a -
      algebraMap R (HahnSeries ℝ κ) e) ≤ 1 :=
    (Valuation.map_sub _ _ _).trans (max_le hu.le he1)
  have hlt : absVal (y / algebraMap R (HahnSeries ℝ κ) a -
      algebraMap R (HahnSeries ℝ κ) e) < 1 := by
    refine (residue_eq_zero_iff h1).1 ?_
    simp only [residue, HahnSeries.coeff_sub] at he ⊢
    rw [he, sub_self]
  refine ⟨a * e, absVal.isEquiv_valuation_valuationSubring.lt_iff_lt.1 ?_⟩
  have hy' : y - algebraMap R (HahnSeries ℝ κ) (a * e) =
      algebraMap R (HahnSeries ℝ κ) a *
        (y / algebraMap R (HahnSeries ℝ κ) a - algebraMap R (HahnSeries ℝ κ) e) := by
    rw [map_mul, mul_sub, mul_div_cancel₀ _ ha0]
  rw [hy', map_mul, ha]
  exact mul_lt_of_lt_one_right ((Valuation.pos_iff _).2 hy) hlt

/-- The residue map of the valuation ring of `R`, pulled back from `Ω`, onto `κ`. -/
private noncomputable def residueComap :
    (absVal.comap (algebraMap R (HahnSeries ℝ κ))).valuationSubring →+* κ :=
  residueRingHom.comp (((algebraMap R (HahnSeries ℝ κ)).comp
    (absVal.comap (algebraMap R (HahnSeries ℝ κ))).valuationSubring.subtype).codRestrict
      absVal.integer fun x => (Valuation.mem_integer_iff _ _).2 x.2)

/-- A field `R` with a map into `Ω` satisfies hypothesis A of Kaplansky (Definition 5.2.1), for the valuation pulled back from `Ω`, when `κ` is algebraically closed, the values of `R` are all values of `Ω` and its residues are all of `κ` (Volume 10, Step 4 of the proof of Theorem 5.2.5(b)). The value group `ℝ` is divisible, and the residue field is `κ`, in which every non-constant polynomial has a root. -/
theorem satisfiesHypothesisA_comap {p : ℕ} [Fact p.Prime] [IsAlgClosed κ]
    (hval : ∀ x : HahnSeries ℝ κ, x ≠ 0 →
      ∃ a : R, absVal (algebraMap R (HahnSeries ℝ κ) a) = absVal x)
    (hres : ∀ c : κ, ∃ e : R, absVal (algebraMap R (HahnSeries ℝ κ) e) ≤ 1 ∧
      residue (algebraMap R (HahnSeries ℝ κ) e) = c) :
    SatisfiesHypothesisA (absVal.comap (algebraMap R (HahnSeries ℝ κ))).valuationSubring p := by
  have hp : p.Prime := Fact.out
  have hv := (absVal.comap (algebraMap R (HahnSeries ℝ κ))).isEquiv_valuation_valuationSubring
  refine ⟨fun γ => ?_, fun n hn b c => ?_⟩
  · obtain ⟨x, hx⟩ :=
      (absVal.comap (algebraMap R (HahnSeries ℝ κ))).valuationSubring.valuation_surjective γ
    have hx0 : algebraMap R (HahnSeries ℝ κ) x ≠ 0 := by
      intro h
      rw [(map_eq_zero_iff _ (algebraMap R (HahnSeries ℝ κ)).injective).1 h, map_zero] at hx
      exact γ.ne_zero hx.symm
    have hr : 0 < absVal (algebraMap R (HahnSeries ℝ κ) x) ^ ((p : ℝ)⁻¹) :=
      NNReal.rpow_pos ((Valuation.pos_iff _).2 hx0)
    obtain ⟨z, hz⟩ := exists_absVal_eq (κ := κ) hr
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [map_zero] at hz
      exact hr.ne hz
    obtain ⟨y, hy⟩ := hval z hz0
    have hy0 : y ≠ 0 := by
      rintro rfl
      rw [map_zero, map_zero] at hy
      exact hz0 ((Valuation.zero_iff _).1 hy.symm)
    refine ⟨Units.mk0 ((absVal.comap (algebraMap R (HahnSeries ℝ κ))).valuationSubring.valuation y)
      ((Valuation.ne_zero_iff _).2 hy0), Units.ext ?_⟩
    rw [Units.val_pow_eq_pow_val, Units.val_mk0, ← map_pow, ← hx]
    refine (Valuation.IsEquiv.eq_iff hv).1 ?_
    rw [map_pow, Valuation.comap_apply, Valuation.comap_apply, hy, hz,
      NNReal.rpow_inv_natCast_pow _ hp.ne_zero]
  · have hsurj : Function.Surjective (residueComap (R := R) (κ := κ)) := fun c => by
      obtain ⟨e, he1, he⟩ := hres c
      exact ⟨⟨e, he1⟩, he⟩
    have hker : RingHom.ker (residueComap (R := R) (κ := κ)) = maximalIdeal _ := by
      ext x
      rw [RingHom.mem_ker, ValuationSubring.valuation_lt_one_iff, ← hv.lt_one_iff_lt_one]
      exact residueRingHom_eq_zero_iff
    have : IsAlgClosed (ResidueField
        (absVal.comap (algebraMap R (HahnSeries ℝ κ))).valuationSubring) :=
      IsAlgClosed.of_ringEquiv κ _ ((Ideal.quotEquivOfEq hker).symm.trans
        (RingHom.quotientKerEquivOfSurjective hsurj)).symm
    have hQ : (∑ i : Fin n, C (b i) * X ^ p ^ (i : ℕ) + C c).degree < (X ^ p ^ n : (ResidueField
        (absVal.comap (algebraMap R (HahnSeries ℝ κ))).valuationSubring)[X]).degree := by
      rw [degree_X_pow]
      refine (degree_add_le _ _).trans_lt (max_lt ((degree_sum_le _ _).trans_lt ?_)
        (degree_C_le.trans_lt (by exact_mod_cast pow_pos hp.pos n)))
      refine (Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun i _ => ?_
      exact (degree_C_mul_X_pow_le _ _).trans_lt
        (by exact_mod_cast Nat.pow_lt_pow_right hp.one_lt i.2)
    have hdeg : (X ^ p ^ n + (∑ i : Fin n, C (b i) * X ^ p ^ (i : ℕ) + C c)).degree ≠ 0 := by
      rw [degree_add_eq_left_of_degree_lt hQ, degree_X_pow]
      exact_mod_cast (pow_pos hp.pos n).ne'
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root _ hdeg
    refine ⟨x, ?_⟩
    rw [IsRoot.def] at hx
    simpa [eval_finsetSum, add_assoc] using hx

/-- `Ω` is a maximal immediate extension of a field `R` with a map into `Ω`, for the valuation pulled back from `Ω`, when the values of `R` are all values of `Ω` and its residues are all of `κ` (Volume 10, Step 4 of the proof of Theorem 5.2.5(b)). `Ω` is maximal by Theorem 5.1.5(a). -/
theorem isMaximalImmediateExtension_absVal
    (hval : ∀ x : HahnSeries ℝ κ, x ≠ 0 →
      ∃ a : R, absVal (algebraMap R (HahnSeries ℝ κ) a) = absVal x)
    (hres : ∀ c : κ, ∃ e : R, absVal (algebraMap R (HahnSeries ℝ κ) e) ≤ 1 ∧
      residue (algebraMap R (HahnSeries ℝ κ) e) = c) :
    IsMaximalImmediateExtension (absVal.comap (algebraMap R (HahnSeries ℝ κ))).valuationSubring
      (absVal (κ := κ)).valuationSubring :=
  ⟨isExtension_valuationSubring fun _ => rfl, isImmediate_absVal hval hres,
    isMaximallyComplete_absVal κ⟩

variable {k : Type u} [Field k] [Algebra k κ]

/-- **Step 4 of the proof of Theorem 5.2.5(b)** (Volume 10, Kaplansky's theorem), from Kaplansky's uniqueness theorem (Theorem 5.2.4, Appendix A.4.15), which is proved (`Monomialization.kaplanskyUniqueness`). Let `κ` be algebraically closed of characteristic `p`, the standing convention, and `E` a subfield of `Ω` with value group `ℝ` and residue field `κ`: every non-zero `x ∈ Ω` has `a ∈ E` with `|a| = |x|`, and every `c ∈ κ` is the residue of some `e ∈ E` with `|e| ≤ 1`. Let `σ : E → Ω` be an isometric embedding, which need not fix `k`, whose image also has residue field `κ`. Then there is an isometric automorphism `g` of `Ω` with `g|_E = σ`. -/
theorem exists_isIsometric_of_kaplanskyUniqueness {p : ℕ}
    [Fact p.Prime] [CharP κ p] [IsAlgClosed κ] {E : IntermediateField k (HahnSeries ℝ κ)}
    (hval : ∀ x : HahnSeries ℝ κ, x ≠ 0 → ∃ a : E, absVal (a : HahnSeries ℝ κ) = absVal x)
    (hres : ∀ c : κ, ∃ e : E, absVal (e : HahnSeries ℝ κ) ≤ 1 ∧ residue (e : HahnSeries ℝ κ) = c)
    {σ : E →+* HahnSeries ℝ κ} (hσ : IsIsometricEmbedding σ)
    (hres' : ∀ c : κ, ∃ e : E, absVal (σ e) ≤ 1 ∧ residue (σ e) = c) :
    ∃ g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ, IsIsometric g ∧ ∀ f : E, g f = σ f := by
  have : CharP (HahnSeries ℝ κ) p :=
    charP_of_injective_algebraMap (algebraMap κ (HahnSeries ℝ κ)).injective p
  have : CharP E p :=
    (RingHom.charP_iff (algebraMap E (HahnSeries ℝ κ)) (algebraMap E _).injective p).mpr ‹_›
  have h₁ := isMaximalImmediateExtension_absVal (R := E) hval hres
  have hV : (absVal.comap σ).valuationSubring =
      (absVal.comap (algebraMap E (HahnSeries ℝ κ))).valuationSubring := by
    rw [Valuation.ext (v₁ := absVal.comap σ)
      (v₂ := absVal.comap (algebraMap E (HahnSeries ℝ κ))) hσ]
  have h₂ : @IsMaximalImmediateExtension E _ (HahnSeries ℝ κ) _ σ.toAlgebra
      (absVal.comap (algebraMap E (HahnSeries ℝ κ))).valuationSubring
      (absVal (κ := κ)).valuationSubring := by
    let _ : Algebra E (HahnSeries ℝ κ) := σ.toAlgebra
    rw [← hV]
    exact isMaximalImmediateExtension_absVal (R := E)
      (fun x hx => (hval x hx).imp fun a ha => (hσ a).trans ha) hres'
  have key := kaplanskyUniqueness E p _ (satisfiesHypothesisA_comap (R := E) hval hres)
  obtain ⟨g, hg⟩ := @key (HahnSeries ℝ κ) (HahnSeries ℝ κ) _ _ _ σ.toAlgebra _ _ h₁ h₂
  have hW : ∀ y, absVal (g y) ≤ 1 ↔ absVal y ≤ 1 := fun y => by
    have h := SetLike.ext_iff.1 hg y
    rw [ValuationSubring.mem_comap] at h
    exact h
  have hgc : ∀ f : E, g f = σ f := fun f => @AlgEquiv.commutes _ _ _ _ _ _ _ σ.toAlgebra g f
  refine ⟨@AlgEquiv.toRingEquiv _ _ _ _ _ _ _ σ.toAlgebra g, fun f => ?_, hgc⟩
  change absVal (g f) = absVal f
  by_cases hf : f = 0
  · rw [hf, map_zero]
  obtain ⟨a, ha⟩ := hval f hf
  have ha0 : (a : HahnSeries ℝ κ) ≠ 0 := by
    intro h
    rw [h, map_zero] at ha
    exact hf ((Valuation.zero_iff _).1 ha.symm)
  have hga : absVal (g a) = absVal f := by
    rw [show g (a : HahnSeries ℝ κ) = σ a from hgc a, hσ a, ha]
  have h1 : absVal (g (f / a)) ≤ 1 := (hW _).2 (by
    rw [map_div₀, ha, div_self ((Valuation.ne_zero_iff _).2 hf)])
  have h2 : absVal (g (a / f)) ≤ 1 := (hW _).2 (by
    rw [map_div₀, ha, div_self ((Valuation.ne_zero_iff _).2 hf)])
  have e1 : absVal (g f) = absVal (g (f / a)) * absVal f := by
    rw [← hga, ← map_mul, ← map_mul, div_mul_cancel₀ _ ha0]
  have e2 : absVal f = absVal (g (a / f)) * absVal (g f) := by
    rw [← hga, ← map_mul, ← map_mul, div_mul_cancel₀ _ hf]
  refine le_antisymm ?_ ?_
  · rw [e1]
    exact mul_le_of_le_one_left zero_le h1
  · calc absVal f = _ := e2
      _ ≤ absVal (g f) := mul_le_of_le_one_left zero_le h2

end Singularity.Charts
