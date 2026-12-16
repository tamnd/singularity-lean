/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Singularity.Flows.Proof.Large.Residue

/-!
# Gauss formulas and isometric extensions along independent tuples

For the extension of isometric embeddings into a large valued field `P` (item F13 of the plan for Statement F), this file extends an embedding `σ : M → P` of a subfield isometrically to `M(a)` for two kinds of tuples `a`. It is the abstract form of `Singularity/Charts/GaussEmbedding.lean` and of the Gauss formulas in `Singularity/Charts/LargeModel.lean`.

## Main results

* `Singularity.LargeField.exists_extend_adjoin`: if `a` is algebraically independent over `M` and `v (G^σ(a')) = v (G(a))` for every polynomial `G` over `M`, then `σ` extends to an isometric embedding of `M(a)` that sends `a` to `a'`.
* `Singularity.LargeField.valuation_eval₂_eq_sup_of_res`: the Gauss formula `v (G^σ(ω)) = max_d v (σ (G_d))` for a tuple `ω` of absolute value at most `1` whose residues are algebraically independent over the residues of `σ`.
* `Singularity.LargeField.valuation_eval₂_eq_sup_of_linearIndependent`: the Gauss formula `v (G^σ(a)) = max_d v (σ (G_d)) v(a)^d` for a tuple `a` whose logarithmic values are linearly independent over `ℚ` modulo a subspace containing those of `σ`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

namespace Singularity.LargeField

variable {P : Type*} [Field P] {v : Valuation P ℝ≥0}

/-- A sum whose terms have pairwise distinct absolute values has the largest of them as its absolute value. -/
theorem valuation_sum_eq_sup {α : Type*} (s : Finset α) (f : α → P)
    (hf : Set.InjOn (fun a => v (f a)) s) : v (∑ a ∈ s, f a) = s.sup fun a => v (f a) := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  obtain ⟨j, hj, hmax⟩ := s.exists_max_image (fun a => v (f a)) hs
  rw [v.map_sum_eq_of_lt hj fun i hi => ?_]
  · exact le_antisymm (Finset.le_sup (f := fun a => v (f a)) hj) (Finset.sup_le hmax)
  obtain ⟨his, hij⟩ := Finset.mem_sdiff.1 hi
  exact (hmax i his).lt_of_ne fun h => Finset.notMem_singleton.1 hij (hf his hj h)

theorem res_prod {ι : Type*} (s : Finset ι) {f : ι → P} (hf : ∀ i ∈ s, v (f i) ≤ 1) :
    res v (∏ i ∈ s, f i) = ∏ i ∈ s, res v (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have hs : ∀ i ∈ s, v (f i) ≤ 1 := fun i hi => hf i (Finset.mem_cons_of_mem hi)
    have hp : v (∏ i ∈ s, f i) ≤ 1 := by
      rw [map_prod]
      exact Finset.prod_le_one hs
    rw [Finset.prod_cons, Finset.prod_cons, res_mul (hf a (Finset.mem_cons_self a s)) hp, ih hs]

/-- **Isometric embeddings along algebraically independent tuples.** Let `σ : M → P` be an embedding of a subfield of a valued field `(P', v')`, `a` a tuple of `P'` algebraically independent over `M`, and `a'` a tuple of `P` with `v (G^σ(a')) = v' (G(a))` for every polynomial `G` over `M`. Then `σ` extends to an isometric embedding of `M(a)` that sends `a` to `a'`: the map `G(a) / H(a) ↦ G^σ(a') / H^σ(a')`. The two fields may be equal. -/
theorem exists_extend_adjoin {P' : Type*} [Field P'] {v' : Valuation P' ℝ≥0} {M : Subfield P'}
    (σ : M →+* P) {ι : Type*} {a : ι → P'} {a' : ι → P}
    (hind : AlgebraicIndependent M a)
    (ha' : ∀ G : MvPolynomial ι M, v (G.eval₂ σ a') = v' (MvPolynomial.aeval a G)) :
    ∃ τ : IntermediateField.adjoin M (Set.range a) →+* P, (∀ x, v (τ x) = v' x) ∧
      (∀ f : M, τ (algebraMap M _ f) = σ f) ∧
      ∀ i, τ ⟨a i, IntermediateField.subset_adjoin M _ ⟨i, rfl⟩⟩ = a' i := by
  set ψ : MvPolynomial ι M →+* P := MvPolynomial.eval₂Hom σ a'
  have hψ : Function.Injective ψ := (injective_iff_map_eq_zero ψ).2 fun G hG =>
    algebraicIndependent_iff.1 hind G <| (Valuation.zero_iff v').1 <| by
      rw [← ha' G, show G.eval₂ σ a' = ψ G from rfl, hG, map_zero]
  set Ma := IntermediateField.adjoin M (Set.range a)
  let R : Ma →ₐ[M] FractionRing (MvPolynomial ι M) := AlgebraicIndependent.reprField hind
  let L : FractionRing (MvPolynomial ι M) →+* P :=
    IsFractionRing.lift (K := FractionRing (MvPolynomial ι M)) hψ
  have hτ₀ : ∀ z : Ma, v (L (R z)) = v' (z : P') := by
    intro z
    have hz := AlgebraicIndependent.lift_reprField hind z
    obtain ⟨⟨G, H⟩, hGH⟩ := IsLocalization.mk'_surjective
      (nonZeroDivisors (MvPolynomial ι M)) (R z)
    dsimp only at hGH
    rw [← hz]
    change v (L (R z)) = v' (IsFractionRing.lift _ (R z))
    rw [← hGH, IsFractionRing.lift_mk',
      IsFractionRing.lift_mk' (algebraicIndependent_iff_injective_aeval.2 hind), map_div₀,
      map_div₀]
    exact congrArg₂ (· / ·) (ha' G) (ha' H)
  refine ⟨L.comp (R : Ma →+* FractionRing (MvPolynomial ι M)), fun x => hτ₀ x, fun f => ?_,
    fun i => ?_⟩
  · rw [RingHom.comp_apply, RingHom.coe_coe, AlgHom.commutes,
      IsScalarTower.algebraMap_apply M (MvPolynomial ι M) (FractionRing (MvPolynomial ι M)),
      IsFractionRing.lift_algebraMap]
    simp [ψ, MvPolynomial.algebraMap_eq]
  · have h1 : (⟨a i, IntermediateField.subset_adjoin M _ ⟨i, rfl⟩⟩ :
        Ma) =
        AlgebraicIndependent.aevalEquivField hind (algebraMap _ _ (MvPolynomial.X i)) :=
      Subtype.ext (by
        rw [AlgebraicIndependent.aevalEquivField_algebraMap_apply_coe, MvPolynomial.aeval_X])
    have h2 : R (AlgebraicIndependent.aevalEquivField hind
        (algebraMap _ _ (MvPolynomial.X i : MvPolynomial ι M))) =
        algebraMap _ (FractionRing (MvPolynomial ι M)) (MvPolynomial.X i : MvPolynomial ι M) :=
      (AlgebraicIndependent.aevalEquivField hind).symm_apply_apply _
    rw [RingHom.comp_apply, h1, RingHom.coe_coe, h2, IsFractionRing.lift_algebraMap]
    simp [ψ]

/-- **The Gauss formula for residually independent tuples.** Let `σ : R → P` be a map of fields and `ω` a tuple of absolute value at most `1` whose residues are algebraically independent over the residue field of `σ(R)`. Then `v (G^σ(ω)) = max_d v (σ (G_d))` for every polynomial `G` over `R`: after dividing by a coefficient of largest absolute value, the residue of `G^σ(ω)` is a nonzero polynomial in the residues of `ω`. -/
theorem valuation_eval₂_eq_sup_of_res {R ι : Type*} [Field R] (σ : R →+* P) {ω : ι → P}
    (hω : ∀ i, v (ω i) ≤ 1)
    (hind : AlgebraicIndependent (resSubfield v σ.fieldRange) fun i => res v (ω i))
    (G : MvPolynomial ι R) :
    v (G.eval₂ σ ω) = G.support.sup fun d => v (σ (G.coeff d)) := by
  classical
  rcases G.support.eq_empty_or_nonempty with h | hne
  · rw [MvPolynomial.support_eq_empty.1 h]
    simp
  obtain ⟨d₀, hd₀, hmax⟩ := G.support.exists_max_image (fun d => v (σ (G.coeff d))) hne
  set m := σ (G.coeff d₀)
  have hm0 : m ≠ 0 := (map_ne_zero σ).2 (MvPolynomial.mem_support_iff.1 hd₀)
  have hvm : 0 < v m := (Valuation.pos_iff _).2 hm0
  set c : (ι →₀ ℕ) → P := fun d => σ (G.coeff d) / m
  have hc1 : ∀ d, v (c d) ≤ 1 := fun d => by
    by_cases hd : d ∈ G.support
    · rw [map_div₀, div_le_one₀ hvm]
      exact hmax d hd
    · simp [c, MvPolynomial.notMem_support_iff.1 hd]
  have hcm : ∀ d, c d ∈ σ.fieldRange := fun d =>
    ⟨G.coeff d / G.coeff d₀, by simp [c, m, map_div₀]⟩
  have hmon : ∀ d : ι →₀ ℕ, ∀ i ∈ d.support, v (ω i ^ d i) ≤ 1 := fun d i _ => by
    rw [map_pow]
    exact pow_le_one₀ zero_le (hω i)
  have hmon' : ∀ d : ι →₀ ℕ, v (∏ i ∈ d.support, ω i ^ d i) ≤ 1 := fun d => by
    rw [map_prod]
    exact Finset.prod_le_one (hmon d)
  set H := ∑ d ∈ G.support, c d * ∏ i ∈ d.support, ω i ^ d i
  have hG : G.eval₂ σ ω = m * H := by
    rw [MvPolynomial.eval₂_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [c]
    field_simp
  have hterm : ∀ d ∈ G.support, v (c d * ∏ i ∈ d.support, ω i ^ d i) ≤ 1 := fun d _ => by
    rw [map_mul]
    exact mul_le_one' (hc1 d) (hmon' d)
  have hH1 : v H ≤ 1 := Valuation.map_sum_le _ hterm
  let K₀ := resSubfield v σ.fieldRange
  let Gb : MvPolynomial ι K₀ := ∑ d ∈ G.support,
    MvPolynomial.monomial d (⟨res v (c d), c d, hcm d, hc1 d, rfl⟩ : K₀)
  have hGb : MvPolynomial.aeval (fun i => res v (ω i)) Gb = res v H := by
    rw [res_sum _ hterm, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [MvPolynomial.aeval_monomial, res_mul (hc1 d) (hmon' d), res_prod _ (hmon d), Finsupp.prod]
    refine congrArg₂ (· * ·) rfl (Finset.prod_congr rfl fun i _ => (res_pow (hω i) _).symm)
  have hGb0 : Gb ≠ 0 := by
    intro h0
    have h := congrArg (fun p : MvPolynomial ι K₀ => p.coeff d₀) h0
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single d₀ (fun d _ hd => by
      simp [MvPolynomial.coeff_monomial, hd]) (fun h => absurd hd₀ h)] at h
    have h1 := congrArg Subtype.val h
    have hcd : σ (G.coeff d₀) / m = 1 := div_self hm0
    simp [c, hcd, res_one] at h1
  have hres : res v H ≠ 0 := by
    rw [← hGb]
    exact fun h => hGb0 (algebraicIndependent_iff.1 hind Gb h)
  rw [hG, map_mul, (res_ne_zero_iff hH1).1 hres, mul_one]
  exact le_antisymm (Finset.le_sup (f := fun d => v (σ (G.coeff d))) hd₀) (Finset.sup_le hmax)

/-- **The Gauss formula for independent values.** Let `σ : R → P` be a map of fields, `V` a `ℚ`-subspace of `ℝ` that contains `log v (σ f)` for every nonzero `f`, and `a` a tuple of nonzero elements whose logarithmic values are linearly independent over `ℚ` modulo `V`. Then `v (G^σ(a)) = max_d v (σ (G_d)) v(a)^d` for every polynomial `G` over `R`: the terms have pairwise distinct absolute values. -/
theorem valuation_eval₂_eq_sup_of_linearIndependent {R J : Type*} [Field R] (σ : R →+* P)
    (V : Submodule ℚ ℝ) (hV : ∀ f : R, f ≠ 0 → Real.log (v (σ f)) ∈ V) {a : J → P}
    (ha0 : ∀ j, a j ≠ 0) (ha : LinearIndependent ℚ fun j => V.mkQ (Real.log (v (a j))))
    (G : MvPolynomial J R) :
    v (G.eval₂ σ a) =
      G.support.sup fun d => v (σ (G.coeff d)) * ∏ j ∈ d.support, v (a j) ^ d j := by
  classical
  have hpos : ∀ {x : P}, x ≠ 0 → (0 : ℝ) < v x := fun hx =>
    NNReal.coe_pos.2 ((Valuation.pos_iff _).2 hx)
  have hc0 : ∀ d ∈ G.support, σ (G.coeff d) ≠ 0 := fun d hd =>
    (map_ne_zero σ).2 (MvPolynomial.mem_support_iff.1 hd)
  have hprod0 : ∀ d : J →₀ ℕ, ∏ j ∈ d.support, a j ^ d j ≠ 0 := fun d =>
    Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (ha0 j)
  set L : (J →₀ ℕ) → ℝ := fun d => ∑ j ∈ d.support, (d j : ℝ) * Real.log (v (a j))
  have hlog : ∀ d ∈ G.support, Real.log (v (σ (G.coeff d) * ∏ j ∈ d.support, a j ^ d j)) =
      Real.log (v (σ (G.coeff d))) + L d := fun d hd => by
    rw [map_mul, NNReal.coe_mul, Real.log_mul (hpos (hc0 d hd)).ne' (hpos (hprod0 d)).ne',
      map_prod, NNReal.coe_prod, Real.log_prod (fun j _ => ?_)]
    · simp only [map_pow, NNReal.coe_pow, Real.log_pow, L]
    · rw [map_pow, NNReal.coe_pow]
      exact (pow_pos (hpos (ha0 j)) _).ne'
  have key : ∀ d : J →₀ ℕ, V.mkQ (L d) =
      Finsupp.linearCombination ℚ (fun j => V.mkQ (Real.log (v (a j))))
        (d.mapRange ((↑) : ℕ → ℚ) Nat.cast_zero) := fun d => by
    rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index
      (h := fun j (q : ℚ) => q • V.mkQ (Real.log (v (a j)))) (fun j => zero_smul ℚ _),
      Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← map_smul, Rat.smul_def, Rat.cast_natCast]
  rw [MvPolynomial.eval₂_eq, valuation_sum_eq_sup]
  · refine Finset.sup_congr rfl fun d _ => ?_
    rw [map_mul, map_prod]
    simp only [map_pow]
  · intro d hd d' hd' h
    have h1 := congrArg (fun x : ℝ≥0 => Real.log x) h
    simp only at h1
    rw [hlog d hd, hlog d' hd'] at h1
    have hmem : Real.log (v (σ (G.coeff d'))) - Real.log (v (σ (G.coeff d))) ∈ V :=
      V.sub_mem (hV _ (MvPolynomial.mem_support_iff.1 hd'))
        (hV _ (MvPolynomial.mem_support_iff.1 hd))
    have h2 : V.mkQ (L d) = V.mkQ (L d') := by
      rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      convert hmem using 1
      linarith
    rw [key, key] at h2
    exact Finsupp.mapRange_injective _ Nat.cast_zero Nat.cast_injective (ha h2)

end Singularity.LargeField
