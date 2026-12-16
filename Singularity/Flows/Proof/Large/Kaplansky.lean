/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Singularity.Flows.Proof.Large.Defs
import Singularity.Flows.Proof.Large.Residue
import Singularity.Monomialization.Valuation.KaplanskyExtension
import Singularity.Monomialization.Valuation.KaplanskyUnique

/-!
# The Kaplansky step in a large valued field

For the extension of isometric embeddings into a large valued field `P` (item F13 of the plan for Statement F), this file proves the last step: an isometric embedding of a subfield `E` of `P` with all values and all residues of `P` extends to an isometric automorphism of `P`, when the image of `E` also has all residues. It is the abstract form of `Singularity/Charts/LargeKaplansky.lean`, where `P` is a Hahn field.

## Main results

* `Singularity.IsSphericallyComplete.isMaximallyComplete`: a spherically complete field is maximally complete, since the closed balls around the terms of a pseudo-Cauchy sequence are nested.
* `Singularity.LargeField.isImmediate_of_forall`: `P` is an immediate extension of a field with all values and all residues of `P`.
* `Singularity.LargeField.satisfiesHypothesisA_comap`: such a field satisfies hypothesis A of Kaplansky when `P` is algebraically closed and `v` is onto.
* `Singularity.LargeField.exists_ringEquiv_of_kaplansky`: the extension to an isometric automorphism, or to an isometric isomorphism onto a second spherically complete field, from Kaplansky's uniqueness theorem (`Monomialization.kaplanskyUniqueness`).

## The choices

Characteristic `p` is the standing convention, as in `Singularity/Charts/LargeKaplansky.lean`: Kaplansky's theorem is stated for fields of characteristic `p`. The value group of `E` is `ℝ`, which is divisible, and its residue field is the residue field of `P`, which is algebraically closed, so hypothesis A holds.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Polynomial IsLocalRing Singularity.Monomialization

universe u

section Maximal

variable {P : Type u} [Field P] {v : Valuation P ℝ≥0}
  {ι : Type*} [LinearOrder ι] [SuccOrder ι] [NoMaxOrder ι] {a : ι → P}

/-- In a pseudo-Cauchy sequence, `v (a σ - a ρ) = v (a (ρ + 1) - a ρ)` for `ρ < σ`. -/
theorem Singularity.LargeField.valuation_sub_of_isPseudoCauchy (ha : IsPseudoCauchy v a)
    {ρ σ : ι} (h : ρ < σ) : v (a σ - a ρ) = v (a (Order.succ ρ) - a ρ) := by
  rcases (Order.succ_le_of_lt h).eq_or_lt with h' | h'
  · rw [h']
  · rw [show a σ - a ρ = (a σ - a (Order.succ ρ)) + (a (Order.succ ρ) - a ρ) by ring]
    exact Valuation.map_add_eq_of_lt_right _ (ha (Order.lt_succ ρ) h')

/-- In a pseudo-Cauchy sequence the radii `v (a (ρ + 1) - a ρ)` strictly decrease. -/
theorem Singularity.LargeField.valuation_succ_sub_lt (ha : IsPseudoCauchy v a) {ρ σ : ι}
    (h : ρ < σ) : v (a (Order.succ σ) - a σ) < v (a (Order.succ ρ) - a ρ) := by
  rw [← Singularity.LargeField.valuation_sub_of_isPseudoCauchy ha h]
  exact ha h (Order.lt_succ σ)

/-- In a spherically complete field every pseudo-Cauchy sequence has a limit: a common point of the nested closed balls of centre `a ρ` and radius `v (a (ρ + 1) - a ρ)`. -/
theorem Singularity.IsSphericallyComplete.exists_isPseudoLimit (hv : IsSphericallyComplete v)
    [Nonempty ι] (ha : IsPseudoCauchy v a) : ∃ y, IsPseudoLimit v a y := by
  obtain ⟨x, hx⟩ := hv.exists_forall_of_nested a (fun ρ => v (a (Order.succ ρ) - a ρ))
    fun i j hji => by
      rcases lt_trichotomy i j with hij | rfl | hij
      · exact (Singularity.LargeField.valuation_sub_of_isPseudoCauchy ha hij).le
      · simp
      · exact absurd hji (not_le.2 (Singularity.LargeField.valuation_succ_sub_lt ha hij))
  refine ⟨x, Classical.arbitrary ι, fun ρ _ => ?_⟩
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  rw [show x - a ρ = (x - a (Order.succ ρ)) + (a (Order.succ ρ) - a ρ) by ring]
  exact Valuation.map_add_eq_of_lt_right _ ((hx _).trans_lt
    (Singularity.LargeField.valuation_succ_sub_lt ha (Order.lt_succ ρ)))

/-- **A spherically complete field is maximally complete** (Definition 4.6.3), by the criterion of Corollary 4.6.5(a): every pseudo-Cauchy sequence has a limit. -/
theorem Singularity.IsSphericallyComplete.isMaximallyComplete (hv : IsSphericallyComplete v) :
    IsMaximallyComplete v.valuationSubring :=
  isMaximallyComplete_of_forall_exists_isPseudoLimit v fun _ _ _ _ _ _ _ ha =>
    hv.exists_isPseudoLimit ha

end Maximal

namespace Singularity.LargeField

variable {P : Type u} [Field P] {v : Valuation P ℝ≥0} {R : Type u} [Field R] [Algebra R P]

/-- `P` is an immediate extension of a field `R` with a map into `P` whose values are all values of `P` and whose residues are all residues of `P`. For `y ≠ 0` choose `a ∈ R` with `v a = v y` and `e ∈ R` with the residue of `y / a`; then `v (y - a e) < v y`. -/
theorem isImmediate_of_forall
    (hval : ∀ x : P, x ≠ 0 → ∃ a : R, v (algebraMap R P a) = v x)
    (hres : ∀ c : ResidueField v, ∃ e : R, v (algebraMap R P e) ≤ 1 ∧
      res v (algebraMap R P e) = c) :
    IsImmediate R v.valuationSubring := by
  refine isImmediate_iff.2 fun y hy => ?_
  obtain ⟨a, ha⟩ := hval y hy
  have ha0 : algebraMap R P a ≠ 0 := by
    intro h
    rw [h, map_zero] at ha
    exact hy ((Valuation.zero_iff _).1 ha.symm)
  have hu : v (y / algebraMap R P a) = 1 := by
    rw [map_div₀, ha, div_self ((Valuation.ne_zero_iff _).2 hy)]
  obtain ⟨e, he1, he⟩ := hres (res v (y / algebraMap R P a))
  have hlt : v (y / algebraMap R P a - algebraMap R P e) < 1 :=
    (res_eq_res_iff hu.le he1).1 he.symm
  refine ⟨a * e, v.isEquiv_valuation_valuationSubring.lt_iff_lt.1 ?_⟩
  have hy' : y - algebraMap R P (a * e) =
      algebraMap R P a * (y / algebraMap R P a - algebraMap R P e) := by
    rw [map_mul, mul_sub, mul_div_cancel₀ _ ha0]
  rw [hy', map_mul, ha]
  exact mul_lt_of_lt_one_right ((Valuation.pos_iff _).2 hy) hlt

/-- The residue map of the valuation ring of `R`, pulled back from `P`, into the residue field of `P`. -/
private noncomputable def residueComap :
    (v.comap (algebraMap R P)).valuationSubring →+* ResidueField v :=
  (IsLocalRing.residue v.valuationSubring).comp (((algebraMap R P).comp
    (v.comap (algebraMap R P)).valuationSubring.subtype).codRestrict v.valuationSubring
      fun x => x.2)

private theorem residueComap_apply (x : (v.comap (algebraMap R P)).valuationSubring) :
    residueComap x = res v (algebraMap R P x) :=
  (res_of_le_one (v := v) (x := algebraMap R P x) x.2).symm

/-- A field `R` with a map into `P` satisfies hypothesis A of Kaplansky (Definition 5.2.1), for the valuation pulled back from `P`, when `P` is algebraically closed, `v` is onto `ℝ≥0`, the values of `R` are all values of `P` and its residues are all residues of `P`. The value group `ℝ` is divisible, and the residue field is that of `P`, which is algebraically closed. -/
theorem satisfiesHypothesisA_comap {p : ℕ} [Fact p.Prime] [IsAlgClosed P]
    (hsurj : Function.Surjective v)
    (hval : ∀ x : P, x ≠ 0 → ∃ a : R, v (algebraMap R P a) = v x)
    (hres : ∀ c : ResidueField v, ∃ e : R, v (algebraMap R P e) ≤ 1 ∧
      res v (algebraMap R P e) = c) :
    SatisfiesHypothesisA (v.comap (algebraMap R P)).valuationSubring p := by
  have hp : p.Prime := Fact.out
  have hv := (v.comap (algebraMap R P)).isEquiv_valuation_valuationSubring
  refine ⟨fun γ => ?_, fun n hn b c => ?_⟩
  · obtain ⟨x, hx⟩ := (v.comap (algebraMap R P)).valuationSubring.valuation_surjective γ
    have hx0 : algebraMap R P x ≠ 0 := by
      intro h
      rw [(map_eq_zero_iff _ (algebraMap R P).injective).1 h, map_zero] at hx
      exact γ.ne_zero hx.symm
    have hr : 0 < v (algebraMap R P x) ^ ((p : ℝ)⁻¹) :=
      NNReal.rpow_pos ((Valuation.pos_iff _).2 hx0)
    obtain ⟨z, hz⟩ := hsurj (v (algebraMap R P x) ^ ((p : ℝ)⁻¹))
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [map_zero] at hz
      exact hr.ne hz
    obtain ⟨y, hy⟩ := hval z hz0
    have hy0 : y ≠ 0 := by
      rintro rfl
      rw [map_zero, map_zero] at hy
      exact hz0 ((Valuation.zero_iff _).1 hy.symm)
    refine ⟨Units.mk0 ((v.comap (algebraMap R P)).valuationSubring.valuation y)
      ((Valuation.ne_zero_iff _).2 hy0), Units.ext ?_⟩
    rw [Units.val_pow_eq_pow_val, Units.val_mk0, ← map_pow, ← hx]
    refine (Valuation.IsEquiv.eq_iff hv).1 ?_
    rw [map_pow, Valuation.comap_apply, Valuation.comap_apply, hy, hz,
      NNReal.rpow_inv_natCast_pow _ hp.ne_zero]
  · have hsurj' : Function.Surjective (residueComap (R := R) (v := v)) := fun c => by
      obtain ⟨e, he1, he⟩ := hres c
      exact ⟨⟨e, he1⟩, (residueComap_apply _).trans he⟩
    have hker : RingHom.ker (residueComap (R := R) (v := v)) = maximalIdeal _ := by
      ext x
      rw [RingHom.mem_ker, residueComap_apply, res_eq_zero_iff (v := v) (x := algebraMap R P x) x.2,
        ValuationSubring.valuation_lt_one_iff, ← hv.lt_one_iff_lt_one]
      rfl
    have : IsAlgClosed (ResidueField v) := isAlgClosed_residueField
    have : IsAlgClosed (IsLocalRing.ResidueField (v.comap (algebraMap R P)).valuationSubring) :=
      IsAlgClosed.of_ringEquiv (ResidueField v) _ ((Ideal.quotEquivOfEq hker).symm.trans
        (RingHom.quotientKerEquivOfSurjective hsurj')).symm
    have hQ : (∑ i : Fin n, C (b i) * X ^ p ^ (i : ℕ) + C c).degree <
        (X ^ p ^ n : (IsLocalRing.ResidueField
          (v.comap (algebraMap R P)).valuationSubring)[X]).degree := by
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

/-- `P` is a maximal immediate extension of a field `R` with a map into `P`, for the valuation pulled back from `P`, when `P` is spherically complete and the values and residues of `R` are all those of `P`. -/
theorem isMaximalImmediateExtension_of_forall (hsc : IsSphericallyComplete v)
    (hval : ∀ x : P, x ≠ 0 → ∃ a : R, v (algebraMap R P a) = v x)
    (hres : ∀ c : ResidueField v, ∃ e : R, v (algebraMap R P e) ≤ 1 ∧
      res v (algebraMap R P e) = c) :
    IsMaximalImmediateExtension (v.comap (algebraMap R P)).valuationSubring v.valuationSubring :=
  ⟨isExtension_valuationSubring fun _ => rfl, isImmediate_of_forall hval hres,
    hsc.isMaximallyComplete⟩

/-- **The Kaplansky step** (Theorem 5.2.4 of Volume 10, Kaplansky's uniqueness theorem, which is proved as `Monomialization.kaplanskyUniqueness`). Let `P'` be algebraically closed and spherically complete of characteristic `p`, with `v'` onto `ℝ≥0`, and `E` a subfield of `P'` with all values and all residues of `P'`. Let `P` be spherically complete and `σ : E → P` an isometric embedding whose image has all residues of `P`. Then `σ` extends to an isometric isomorphism `g : P' → P`. The two fields may be equal, and then `g` is an isometric automorphism. -/
theorem exists_ringEquiv_of_kaplansky {P' : Type u} [Field P'] {v' : Valuation P' ℝ≥0} {p : ℕ}
    [Fact p.Prime] [CharP P' p] [IsAlgClosed P'] (hsc' : IsSphericallyComplete v')
    (hsurj' : Function.Surjective v') (hsc : IsSphericallyComplete v) {E : Subfield P'}
    (hval : ∀ x : P', x ≠ 0 → ∃ a : E, v' (a : P') = v' x)
    (hres : ∀ c : ResidueField v', ∃ e : E, v' (e : P') ≤ 1 ∧ res v' (e : P') = c)
    {σ : E →+* P} (hσ : ∀ x, v (σ x) = v' x)
    (hres' : ∀ c : ResidueField v, ∃ e : E, v (σ e) ≤ 1 ∧ res v (σ e) = c) :
    ∃ g : P' ≃+* P, (∀ x, v (g x) = v' x) ∧ ∀ f : E, g f = σ f := by
  have : CharP E p :=
    (RingHom.charP_iff (algebraMap E P') (algebraMap E P').injective p).mpr ‹_›
  have h₁ := isMaximalImmediateExtension_of_forall (R := E) hsc' hval hres
  have hV : (v.comap σ).valuationSubring = (v'.comap (algebraMap E P')).valuationSubring := by
    rw [Valuation.ext (v₁ := v.comap σ) (v₂ := v'.comap (algebraMap E P')) hσ]
  have hval' : ∀ x : P, x ≠ 0 → ∃ a : E, v (σ a) = v x := fun x hx => by
    obtain ⟨y, hy⟩ := hsurj' (v x)
    have hy0 : y ≠ 0 := fun h0 => hx ((Valuation.zero_iff v).1 (by rw [← hy, h0, map_zero]))
    obtain ⟨a, ha⟩ := hval y hy0
    exact ⟨a, (hσ a).trans (ha.trans hy)⟩
  have h₂ : @IsMaximalImmediateExtension E _ P _ σ.toAlgebra
      (v'.comap (algebraMap E P')).valuationSubring v.valuationSubring := by
    let _ : Algebra E P := σ.toAlgebra
    rw [← hV]
    exact isMaximalImmediateExtension_of_forall (R := E) hsc hval' hres'
  have key := kaplanskyUniqueness E p _
    (satisfiesHypothesisA_comap (R := E) hsurj' hval hres)
  obtain ⟨g, hg⟩ := @key P' P _ _ _ σ.toAlgebra _ _ h₁ h₂
  have hW : ∀ y, v (g y) ≤ 1 ↔ v' y ≤ 1 := fun y => by
    have h := SetLike.ext_iff.1 hg y
    rw [ValuationSubring.mem_comap] at h
    exact h
  have hgc : ∀ f : E, g f = σ f := fun f => @AlgEquiv.commutes _ _ _ _ _ _ _ σ.toAlgebra g f
  refine ⟨@AlgEquiv.toRingEquiv _ _ _ _ _ _ _ σ.toAlgebra g, fun f => ?_, hgc⟩
  change v (g f) = v' f
  by_cases hf : f = 0
  · simp [hf]
  obtain ⟨a, ha⟩ := hval f hf
  have ha0 : (a : P') ≠ 0 := by
    intro h
    rw [h, map_zero] at ha
    exact hf ((Valuation.zero_iff _).1 ha.symm)
  have hga : v (g a) = v' f := by
    rw [show g (a : P') = σ a from hgc a, hσ a, ha]
  have h1 : v (g (f / a)) ≤ 1 := (hW _).2 (by
    rw [map_div₀, ha, div_self ((Valuation.ne_zero_iff _).2 hf)])
  have h2 : v (g (a / f)) ≤ 1 := (hW _).2 (by
    rw [map_div₀, ha, div_self ((Valuation.ne_zero_iff _).2 hf)])
  have e1 : v (g f) = v (g (f / a)) * v' f := by
    rw [← hga, ← map_mul, ← map_mul, div_mul_cancel₀ _ ha0]
  have e2 : v' f = v (g (a / f)) * v (g f) := by
    rw [← hga, ← map_mul, ← map_mul, div_mul_cancel₀ _ hf]
  refine le_antisymm ?_ ?_
  · rw [e1]
    exact mul_le_of_le_one_left zero_le h1
  · calc v' f = _ := e2
      _ ≤ v (g f) := mul_le_of_le_one_left zero_le h2

end Singularity.LargeField
