/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Frame.Triangular
import Singularity.Flows.Proof.Wound.SpanEquations

/-!
# Integral normal bases and the initial reductions

This file is the first part of step L5 of track T-B of item F33 of the plan for the proof of
Statement F (issue #1434), the descent of a triangular frame from an immediate extension. Let `E`
be a field with a valuation `v : E → ℝ≥0`, written multiplicatively. A normal basis of a subspace
`W` of the polynomials over `E` (`Singularity.Wound.NormalBasis`) is integral
(`Singularity.Wound.NormalBasis.IsIntegral`) when all coefficients of its members have absolute
value at most `1`. Every finitely generated `W` has an integral normal basis
(`Singularity.Wound.exists_isIntegral_normalBasis`): the reduction of one generator at a time of
`Singularity.Wound.exists_normalBasis` still works when the new pivot is a coefficient of largest
absolute value.

For a matrix `M` and a set `I` of polynomials over `E`, the polynomials `G` with `linearSubst M G`
in the `E`-span of `I` form a subspace `W`. When `M` has a left inverse and `I` has bounded total
degree, `W` is finitely generated (`Singularity.Wound.fg_comap_linearSubst_span`). The members of
an integral normal basis of `W` have coefficients in the valuation ring of `v`, and their
reductions form a normal basis of the initial reductions of `M` and `I`
(`Singularity.Wound.NormalBasis.reduction`), with the same pivots.

## Main results

* `Singularity.Wound.exists_isIntegral_normalBasis`: a finitely generated subspace has an integral
  normal basis.
* `Singularity.Wound.exists_map_eq_of_valuation_coeff_le_one`: a polynomial with integral
  coefficients comes from the valuation ring.
* `Singularity.Wound.fg_comap_linearSubst_span`: the polynomials carried into the span of `I` by
  `linearSubst M` form a finitely generated subspace.
* `Singularity.Wound.NormalBasis.reduction`: the reductions of integral lifts of a normal basis of
  that subspace form a normal basis of the initial reductions.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPolynomial

open scoped NNReal

namespace Singularity

namespace Wound

variable {E : Type*} [Field E] (v : Valuation E ℝ≥0) {m : ℕ}

/-- A normal basis is **integral** when every coefficient of every member has absolute value at
most `1`. -/
def NormalBasis.IsIntegral {W : Submodule E (MvPolynomial (Fin m) E)} (B : NormalBasis W) :
    Prop :=
  ∀ a α, v ((B.G a).coeff α) ≤ 1

variable {v}

namespace NormalBasis

variable {W : Submodule E (MvPolynomial (Fin m) E)}

/-- Adding one generator to a subspace with an integral normal basis keeps an integral normal
basis: the new pivot is a coefficient of largest absolute value. -/
theorem exists_sup_isIntegral (B : NormalBasis W) (hB : B.IsIntegral v)
    (h : MvPolynomial (Fin m) E) : ∃ B' : NormalBasis (E ∙ h ⊔ W), B'.IsIntegral v := by
  classical
  set h' := h - ∑ a, h.coeff (B.μ a) • B.G a with hh'
  have hWle : W ≤ E ∙ h ⊔ W := le_sup_right
  have hmemh : h ∈ E ∙ h ⊔ W := Submodule.mem_sup_left (Submodule.mem_span_singleton_self h)
  have hsumW : ∑ a, h.coeff (B.μ a) • B.G a ∈ W :=
    Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (B.mem a)
  have hh'μ : ∀ a, h'.coeff (B.μ a) = 0 := by
    intro a
    simp [hh', B.coeff_eq]
  by_cases h0 : h' = 0
  · refine ⟨⟨B.d, B.G, B.μ, fun a => hWle (B.mem a), ?_, B.coeff_eq⟩, hB⟩
    refine sup_le ?_ B.le_span
    rw [Submodule.span_singleton_le_iff_mem, sub_eq_zero.1 h0]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  obtain ⟨ν, hνs, hνmax⟩ :=
    h'.support.exists_max_image (fun α => v (h'.coeff α)) (support_nonempty.2 h0)
  have hν : h'.coeff ν ≠ 0 := mem_support_iff.1 hνs
  have hmax : ∀ α, v (h'.coeff α) ≤ v (h'.coeff ν) := by
    intro α
    by_cases hα : α ∈ h'.support
    · exact hνmax α hα
    · rw [notMem_support_iff.1 hα, map_zero]
      exact zero_le
  set k := (h'.coeff ν)⁻¹ • h' with hk
  have hkν : k.coeff ν = 1 := by rw [hk, coeff_smul, smul_eq_mul, inv_mul_cancel₀ hν]
  have hkμ : ∀ a, k.coeff (B.μ a) = 0 := fun a => by rw [hk, coeff_smul, hh'μ, smul_zero]
  have hkmem : k ∈ E ∙ h ⊔ W := Submodule.smul_mem _ _ (sub_mem hmemh (hWle hsumW))
  have hkint : ∀ α, v (k.coeff α) ≤ 1 := by
    intro α
    have hpos : 0 < v (h'.coeff ν) := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff v).2 hν)
    rw [hk, coeff_smul, smul_eq_mul, map_mul, map_inv₀, inv_mul_le_one₀ hpos]
    exact hmax α
  let G' : Fin (B.d + 1) → MvPolynomial (Fin m) E :=
    Fin.cons k fun a => B.G a - (B.G a).coeff ν • k
  let μ' : Fin (B.d + 1) → Fin m →₀ ℕ := Fin.cons ν B.μ
  have hG'0 : G' 0 = k := rfl
  have hG's : ∀ a, G' a.succ = B.G a - (B.G a).coeff ν • k := fun a => rfl
  have hGspan : ∀ a, B.G a ∈ Submodule.span E (Set.range G') := by
    intro a
    have : B.G a = G' a.succ + (B.G a).coeff ν • G' 0 := by rw [hG's, hG'0, sub_add_cancel]
    rw [this]
    exact add_mem (Submodule.subset_span ⟨_, rfl⟩)
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
  refine ⟨⟨B.d + 1, G', μ', ?_, ?_, ?_⟩, ?_⟩
  · refine Fin.cases hkmem fun a => ?_
    rw [hG's]
    exact sub_mem (hWle (B.mem a)) (Submodule.smul_mem _ _ hkmem)
  · have hW' : W ≤ Submodule.span E (Set.range G') :=
      B.le_span.trans (Submodule.span_le.2 (Set.range_subset_iff.2 hGspan))
    refine sup_le ?_ hW'
    rw [Submodule.span_singleton_le_iff_mem]
    have : h = h'.coeff ν • G' 0 + ∑ a, h.coeff (B.μ a) • B.G a := by
      rw [hG'0, hk, smul_smul, mul_inv_cancel₀ hν, one_smul, hh', sub_add_cancel]
    rw [this]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
      (Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (hGspan a))
  · intro a b
    refine Fin.cases ?_ (fun a => ?_) a <;> refine Fin.cases ?_ (fun b => ?_) b
    · simp only [μ', Fin.cons_zero, hG'0, hkν, ↓reduceIte]
    · simp only [μ', Fin.cons_zero, hG's, coeff_sub, coeff_smul, smul_eq_mul, hkν, mul_one,
        sub_self, (Fin.succ_ne_zero b).symm, ↓reduceIte]
    · simp only [μ', Fin.cons_succ, hG'0, hkμ, Fin.succ_ne_zero, ↓reduceIte]
    · simp only [μ', Fin.cons_succ, hG's, coeff_sub, coeff_smul, smul_eq_mul, hkμ, mul_zero,
        sub_zero, B.coeff_eq, Fin.succ_inj]
  · intro a α
    refine Fin.cases ?_ (fun a => ?_) a
    · exact hkint α
    · show v ((B.G a - (B.G a).coeff ν • k).coeff α) ≤ 1
      rw [coeff_sub, coeff_smul, smul_eq_mul]
      refine (Valuation.map_sub v _ _).trans (max_le (hB a α) ?_)
      rw [map_mul]
      exact mul_le_one' (hB a ν) (hkint α)

end NormalBasis

/-- **Integral normal bases.** Every finitely generated subspace of the polynomials over a valued
field has an integral normal basis. -/
theorem exists_isIntegral_normalBasis {W : Submodule E (MvPolynomial (Fin m) E)} (hW : W.FG) :
    ∃ B : NormalBasis W, B.IsIntegral v := by
  classical
  obtain ⟨T, rfl⟩ := hW
  induction T using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty, Submodule.span_empty]
    exact ⟨⟨0, Fin.elim0, Fin.elim0, fun a => a.elim0, bot_le, fun a => a.elim0⟩,
      fun a => a.elim0⟩
  | insert h T _ ih =>
    rw [Finset.coe_insert, Submodule.span_insert]
    obtain ⟨B, hB⟩ := ih
    exact B.exists_sup_isIntegral hB h

/-- A polynomial whose coefficients have absolute value at most `1` comes from the valuation
ring. -/
theorem exists_map_eq_of_valuation_coeff_le_one {G : MvPolynomial (Fin m) E}
    (hG : ∀ α, v (G.coeff α) ≤ 1) :
    ∃ Gt : MvPolynomial (Fin m) v.valuationSubring,
      MvPolynomial.map (algebraMap v.valuationSubring E) Gt = G := by
  obtain ⟨Gt, hGt⟩ := (mem_range_map_iff_coeffs_subset (f := algebraMap v.valuationSubring E)
      (x := G)).2 fun x hx => by
    obtain ⟨α, -, rfl⟩ := mem_coeffs_iff.1 hx
    exact ⟨⟨_, (Valuation.mem_valuationSubring_iff v _).2 (hG α)⟩, rfl⟩
  exact ⟨Gt, hGt⟩

/-- The polynomials carried into the span of a set of bounded total degree by the linear
substitution of a matrix with a left inverse form a finitely generated subspace. -/
theorem fg_comap_linearSubst_span {M M' : Matrix (Fin m) (Fin m) E} (hM : M * M' = 1)
    {I : Set (MvPolynomial (Fin m) E)} (hI : BoundedTotalDegree I) :
    ((Submodule.span E I).comap (linearSubst M).toLinearMap).FG := by
  have hle : (Submodule.span E I).comap (linearSubst M).toLinearMap ≤
      (Submodule.span E I).map (linearSubst M').toLinearMap := by
    intro G hG
    refine ⟨linearSubst M G, hG, ?_⟩
    change linearSubst M' (linearSubst M G) = G
    rw [← linearSubst_mul_apply, hM, linearSubst_one]
    rfl
  have hfd : FiniteDimensional E ((Submodule.span E I).map (linearSubst M').toLinearMap) :=
    (Submodule.fg_iff_finiteDimensional _).1 (hI.span_fg.map _)
  exact (Submodule.fg_iff_finiteDimensional _).2 (Submodule.finiteDimensional_of_le hle)

namespace NormalBasis

variable {M : Matrix (Fin m) (Fin m) E} {I : Set (MvPolynomial (Fin m) E)}

/-- **The normal basis of the initial reductions.** Given lifts `Gt` to the valuation ring of the
members of a normal basis `B` of the polynomials carried into the span of `I` by `linearSubst M`,
the reductions of the lifts form a normal basis of the initial reductions of `M` and `I`, with the
pivots of `B`. -/
noncomputable def reduction
    (B : NormalBasis ((Submodule.span E I).comap (linearSubst M).toLinearMap))
    (Gt : Fin B.d → MvPolynomial (Fin m) v.valuationSubring)
    (hGt : ∀ a, MvPolynomial.map (algebraMap v.valuationSubring E) (Gt a) = B.G a) :
    NormalBasis (initialReductions v M I) where
  d := B.d
  G a := MvPolynomial.map (IsLocalRing.residue v.valuationSubring) (Gt a)
  μ := B.μ
  mem a := map_residue_mem_initialReductions (by rw [hGt]; exact B.mem a)
  le_span := by
    classical
    rintro _ ⟨G, hG, rfl⟩
    have hexp := B.eq_sum_of_eqn (R := E)
      (B.eqn_of_mem (w := MvPolynomial.map (algebraMap v.valuationSubring E) G) hG)
    simp only [Algebra.algebraMap_self, map_id] at hexp
    have hGt' : G = ∑ a, G.coeff (B.μ a) • Gt a := by
      refine map_injective (algebraMap v.valuationSubring E) Subtype.val_injective ?_
      rw [map_sum]
      conv_lhs => rw [hexp]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [smul_eq_C_mul, smul_eq_C_mul, map_mul, map_C, hGt, coeff_map]
    rw [hGt', map_sum]
    refine Submodule.sum_mem _ fun a _ => ?_
    rw [smul_eq_C_mul, map_mul, map_C, ← smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  coeff_eq a b := by
    have h : ((Gt b).coeff (B.μ a) : E) = if a = b then 1 else 0 := by
      rw [← B.coeff_eq, ← hGt, coeff_map]
      rfl
    show (MvPolynomial.map (IsLocalRing.residue v.valuationSubring) (Gt b)).coeff (B.μ a) = _
    rw [coeff_map]
    split_ifs with hab
    · subst hab
      rw [show (Gt a).coeff (B.μ a) = 1 from Subtype.ext (by simp [h]), map_one]
    · rw [show (Gt b).coeff (B.μ a) = 0 from Subtype.ext (by simp [h, hab]), map_zero]

theorem reduction_G (B : NormalBasis ((Submodule.span E I).comap (linearSubst M).toLinearMap))
    (Gt : Fin B.d → MvPolynomial (Fin m) v.valuationSubring)
    (hGt : ∀ a, MvPolynomial.map (algebraMap v.valuationSubring E) (Gt a) = B.G a) (a : Fin B.d) :
    (B.reduction Gt hGt).G a = MvPolynomial.map (IsLocalRing.residue v.valuationSubring) (Gt a) :=
  rfl

theorem reduction_μ (B : NormalBasis ((Submodule.span E I).comap (linearSubst M).toLinearMap))
    (Gt : Fin B.d → MvPolynomial (Fin m) v.valuationSubring)
    (hGt : ∀ a, MvPolynomial.map (algebraMap v.valuationSubring E) (Gt a) = B.G a) :
    (B.reduction Gt hGt).μ = B.μ :=
  rfl

end NormalBasis

/-- **Integral lifts of a normal basis of the initial reductions.** If `M` has a left inverse and
`I` has bounded total degree, the polynomials carried into the span of `I` by `linearSubst M` have
an integral normal basis `B`, and the members of `B` have lifts `Gt` to the valuation ring. So
`B.reduction Gt hGt` is a normal basis of the initial reductions of `M` and `I`. -/
theorem exists_normalBasis_initialReductions {M M' : Matrix (Fin m) (Fin m) E} (hM : M * M' = 1)
    {I : Set (MvPolynomial (Fin m) E)} (hI : BoundedTotalDegree I) :
    ∃ (B : NormalBasis ((Submodule.span E I).comap (linearSubst M).toLinearMap))
      (Gt : Fin B.d → MvPolynomial (Fin m) v.valuationSubring)
      (_ : ∀ a, MvPolynomial.map (algebraMap v.valuationSubring E) (Gt a) = B.G a),
      B.IsIntegral v := by
  obtain ⟨B, hB⟩ := exists_isIntegral_normalBasis (v := v) (fg_comap_linearSubst_span hM hI)
  choose Gt hGt using fun a => exists_map_eq_of_valuation_coeff_le_one (hB a)
  exact ⟨B, Gt, hGt, hB⟩

end Wound

end Singularity
