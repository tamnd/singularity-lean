/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.DecompositionField
import Mathlib.GroupTheory.CosetCover
import Mathlib.RingTheory.IntegralDomain

/-!
# An étale generator of a subfield of the inertia field

Lemma 1.3.3 of Volume 5 of the handbook ([CP19, Lemma 4.3]) has two parts. The first part is `Singularity.exists_isIntegral_mul_eq_one`. The second part gives an étale generator of `K/K₀` when `v₀` is not trivial, `e = 1`, `d = 1` and the residue extension is separable. The library has the second part in the case `f = [K : K₀]` (`Singularity.exists_isEtaleGenerator_of_finrank_residueField_eq`), where `v₀` has only one extension to `K`. This file proves the second part with several extensions, in its Galois form.

Let `L/F` be a finite Galois extension, let `W` be a valuation subring of `L`, and let `K` be an intermediate field of `L/F` that is contained in the inertia field `F^T` of `W`. Then there is an element `z ∈ K ∩ W` with `F(z) = K`, such that the coefficients of the minimal polynomial `P` of `z` over `F` lie in `W` and `P'(z)` is a unit of `W`. So local uniformization goes up from `W ∩ F` to `W ∩ K`.

The proof follows the classical argument. Let `D` and `I ⊆ D` be the decomposition group and the inertia group of `W`, let `H` be the fixing group of `K`, and let `A = W ∩ F`.

(a) Let `δ ∈ D`, and assume that `w(δ y - y) < 1` for each `y ∈ K` that is integral over `A`. Then `δ ∈ H`. First, `δ` acts trivially on the residue field of `W ∩ E`, where `E` is the fixed field of `D ∩ H`. For an integral element `x` of `E` with `w(τ x) < 1` for `τ ∉ D`, the coefficients of `N(X) = ∏_{τ ∈ H} (X - τ x)` lie in `K` and are integral over `A`, so `w(N(δ x)) < 1`. The factor `δ x - τ x` has value `1` when `τ ∉ D` and `w(δ x - x) = 1`, so `w(δ x - x) < 1`. Then the theory of invariants (`Ideal.Quotient.stabilizerHom_surjective`) gives `τ ∈ D ∩ H` such that `τ⁻¹ δ` acts trivially on the residue field of `W`, that is, `τ⁻¹ δ ∈ I ⊆ H`. So `δ ∈ H`.

(b) By (a), for each `δ ∈ D` with `δ ∉ H`, the residues of the integral elements `y` of `K` with `w(δ y - y) < 1` form a proper subalgebra of the residue extension of `W ∩ K` over `W ∩ F`. A finite-dimensional vector space is not a finite union of proper subspaces over an infinite field, and a finite field has a cyclic group of units. So there is an integral element `x` of `K` with `w(x) = 1` and `w(δ x - x) = 1` for each `δ ∈ D \ H`.

(c) Let `e` be the element of the decomposition field of `Singularity.exists_mem_fixedField_decompositionSubgroup`, and let `e_K = 1 - ∏_{h ∈ H} h(1 - e)`. Then `z = e_K x` is an element of `K` with `w(z - σ z) = 1` for each `σ ∉ H`. So `F(z) = K`, and `P'(z)` is a unit of `W`.

## Main results

* `Singularity.mem_fixingSubgroup_of_valuation_sub_lt_one`: the statement (a).
* `Singularity.exists_ne_zero_forall_notMem_subalgebra`: a finite-dimensional field extension is not a finite union of proper subalgebras and `{0}`.
* `Singularity.exists_isIntegral_valuation_sub_eq_one`: the statement (b).
* `Singularity.exists_etaleGenerator_of_le_inertiaField`: the étale generator of `K/F`.
* `Singularity.hasLocalUniformization_of_le_inertiaField`: local uniformization goes up from `W ∩ F` to `W ∩ K`.

## What is not proved

The handbook states Lemma 1.3.3 with hypotheses on `K/K₀` and `v₀` only: `v` is not trivial, `e = 1`, `d = 1`, and the residue extension is separable. This file has the Galois form, where `K` is a subfield of the inertia field of an extension `W` of `v` to a Galois closure `L`. The passage from the hypotheses of the handbook to the Galois form uses the henselization: `e = d = 1` with a separable residue extension means that `K^h/K₀^h` is unramified, and the henselization of `K₀` is the decomposition field of `W`. The library does not have the henselization or the defect, so this passage is not proved.

## References

* [CP19] V. Cossart and O. Piltant, *Resolution of singularities of arithmetical threefolds*, J. Algebra 529 (2019).
* [ZS2] O. Zariski and P. Samuel, *Commutative Algebra*, Volume II, Chapter VI, Section 12.
-/

open IntermediateField IsLocalRing Polynomial
open scoped Pointwise

namespace Singularity

section Integral

variable {F L : Type*} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L]
  {A : ValuationSubring F} [Algebra A L] [IsScalarTower A F L]

/-- A form of `Singularity.exists_isIntegral_mul_eq_one` inside an intermediate field. Let `M` be an intermediate field of `L/F` and let `x ∈ M ∩ W`. Then there is an element `u ∈ M` with `w(u) = 1` such that `u` and `u x` are integral over `A = W ∩ F`. -/
theorem exists_isIntegral_mul_eq_one_of_mem {W : ValuationSubring L}
    (hW : W.comap (algebraMap F L) = A) (M : IntermediateField F L) {x : L} (hxM : x ∈ M)
    (hx : x ∈ W) : ∃ u ∈ M, IsIntegral A u ∧ IsIntegral A (u * x) ∧ W.valuation u = 1 := by
  letI : Algebra A M := ((algebraMap F M).comp (algebraMap A F)).toAlgebra
  haveI : IsScalarTower A F M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower A M L := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply A F L a]
    exact IsScalarTower.algebraMap_apply F M L _
  have hW' : (W.comap (algebraMap M L)).comap (algebraMap F M) = A := by
    rw [← hW]
    ext a
    rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap, ValuationSubring.mem_comap,
      ← IsScalarTower.algebraMap_apply]
  obtain ⟨u, hui, huxi, hu1⟩ := exists_isIntegral_mul_eq_one hW' (x := (⟨x, hxM⟩ : M))
    (by rw [ValuationSubring.mem_comap]; exact hx)
  refine ⟨u, u.2, hui.algebraMap (B := L), ?_, ?_⟩
  · exact huxi.algebraMap (B := L)
  · exact (valuation_comap_eq_one_iff W (algebraMap M L) u).1 hu1

/-- If the coefficients of the minimal polynomial of `z` over `F` lie in `W`, then `z` is integral over `A = W ∩ F`. -/
theorem isIntegral_of_coeff_minpoly_mem {W : ValuationSubring L}
    (hW : W.comap (algebraMap F L) = A) {z : L}
    (hc : ∀ i, algebraMap F L ((minpoly F z).coeff i) ∈ W) : IsIntegral A z := by
  have hzi : IsIntegral F z := Algebra.IsIntegral.isIntegral z
  have hlift : minpoly F z ∈ Polynomial.lifts (algebraMap A F) :=
    (lifts_iff_coeff_lifts (minpoly F z)).2 fun n =>
      ⟨⟨(minpoly F z).coeff n, by rw [← hW]; exact hc n⟩, rfl⟩
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift (minpoly.monic hzi)
  refine ⟨q, hqm, ?_⟩
  rw [IsScalarTower.algebraMap_eq A F L, ← eval₂_map, hq, ← aeval_def, minpoly.aeval]

end Integral

section Residue

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

/-- If `σ` acts trivially modulo the maximal ideal of `W` on `a, b ∈ W`, then it acts trivially on `a b`. -/
theorem valuation_apply_mul_sub_lt_one {W : ValuationSubring L} {δ : L ≃ₐ[F] L} {a b : L}
    (ha : a ∈ W) (hb : b ∈ W) (h1 : W.valuation (δ a - a) < 1) (h2 : W.valuation (δ b - b) < 1) :
    W.valuation (δ (a * b) - a * b) < 1 := by
  have hδa : δ a ∈ W := by
    have e : δ a = (δ a - a) + a := by ring
    rw [e]
    exact add_mem ((W.valuation_le_one_iff _).1 h1.le) ha
  have e : δ (a * b) - a * b = δ a * (δ b - b) + b * (δ a - a) := by
    rw [map_mul]
    ring
  rw [e]
  refine (Valuation.map_add _ _ _).trans_lt (max_lt ?_ ?_)
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' ((W.valuation_le_one_iff _).2 hδa)) h2
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' ((W.valuation_le_one_iff _).2 hb)) h1

/-- If `σ` acts trivially modulo the maximal ideal of `W` on `a` and `b`, then it acts trivially on `a + b`. -/
theorem valuation_apply_add_sub_lt_one {W : ValuationSubring L} {δ : L ≃ₐ[F] L} {a b : L}
    (h1 : W.valuation (δ a - a) < 1) (h2 : W.valuation (δ b - b) < 1) :
    W.valuation (δ (a + b) - (a + b)) < 1 := by
  have e : δ (a + b) - (a + b) = (δ a - a) + (δ b - b) := by
    rw [map_add]
    ring
  rw [e]
  exact (Valuation.map_add _ _ _).trans_lt (max_lt h1 h2)

end Residue

section Galois

variable {F L : Type*} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L] [IsGalois F L]
  {A : ValuationSubring F} [Algebra A L] [IsScalarTower A F L]

/-- Let `K` be an intermediate field of `L/F` with fixing group `H`, and let `x` be integral over `A`. Then the coefficients of `N(X) = ∏_{τ ∈ H} (X - τ x)` lie in `K` and are integral over `A`. -/
theorem coeff_prod_fixingSubgroup_mem (K : IntermediateField F L) [Fintype K.fixingSubgroup]
    {x : L} (hxi : IsIntegral A x) (i : ℕ) :
    (∏ τ : K.fixingSubgroup, (X - C ((τ : L ≃ₐ[F] L) x))).coeff i ∈ K ∧
      IsIntegral A ((∏ τ : K.fixingSubgroup, (X - C ((τ : L ≃ₐ[F] L) x))).coeff i) := by
  classical
  constructor
  · have hfix : (∏ τ : K.fixingSubgroup, (X - C ((τ : L ≃ₐ[F] L) x))).coeff i ∈
        fixedField K.fixingSubgroup := by
      rw [mem_fixedField_iff]
      intro h hh
      have hmap : (∏ τ : K.fixingSubgroup, (X - C ((τ : L ≃ₐ[F] L) x))).map (h : L →+* L) =
          ∏ τ : K.fixingSubgroup, (X - C ((τ : L ≃ₐ[F] L) x)) := by
        rw [Polynomial.map_prod]
        refine Fintype.prod_equiv (Equiv.mulLeft ⟨h, hh⟩) _ _ fun τ => ?_
        simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, RingHom.coe_coe,
          Equiv.coe_mulLeft, Subgroup.coe_mul, AlgEquiv.mul_apply]
      have := Polynomial.ext_iff.1 hmap i
      rw [coeff_map] at this
      exact this
    rwa [IsGalois.fixedField_fixingSubgroup] at hfix
  · have hmem : (∏ τ : K.fixingSubgroup, (X - C ((τ : L ≃ₐ[F] L) x))) ∈
        Polynomial.lifts (algebraMap (integralClosure A L) L) := by
      rw [lifts_iff_liftsRing]
      refine prod_mem fun τ _ => sub_mem ?_ ?_
      · exact (lifts_iff_liftsRing _ _).1 (X_mem_lifts _)
      · exact (lifts_iff_liftsRing _ _).1 (C_mem_lifts (algebraMap (integralClosure A L) L)
          ⟨(τ : L ≃ₐ[F] L) x, hxi.map (((τ : L ≃ₐ[F] L) : L →ₐ[F] L).restrictScalars A)⟩)
    obtain ⟨c, hc⟩ := (lifts_iff_coeff_lifts _).1 hmem i
    rw [← hc]
    exact c.2

/-- Let `K` be an intermediate field of `L/F` with fixing group `H`, let `D` be the decomposition group of `W`, and let `δ ∈ D` with `w(δ y - y) < 1` for each `y ∈ K` that is integral over `A = W ∩ F`. Let `x` be integral over `A`, fixed by `D ∩ H`, with `w(τ x) < 1` for each `τ ∉ D`. Then `w(δ x - x) < 1`.

The coefficients `c_i` of `N(X) = ∏_{τ ∈ H} (X - τ x)` lie in `K` and are integral over `A`, and `N(x) = 0`. So `N(δ x) = ∑ (c_i - δ c_i) (δ x)^i` has value less than `1`. If `w(δ x - x) = 1`, then each factor `δ x - τ x` of `N(δ x)` has value `1`: for `τ ∈ D` it is `δ x - x`, and for `τ ∉ D` the term `τ x` is small. This is a contradiction. -/
theorem valuation_sub_lt_one_of_isIntegral_of_forall_lt {W : ValuationSubring L}
    (hW : W.comap (algebraMap F L) = A) (K : IntermediateField F L) {δ : L ≃ₐ[F] L}
    (hδD : δ ∈ W.decompositionSubgroup F)
    (hδ : ∀ y ∈ K, IsIntegral A y → W.valuation (δ y - y) < 1) {x : L} (hxi : IsIntegral A x)
    (hxE : x ∈ fixedField (W.decompositionSubgroup F ⊓ K.fixingSubgroup))
    (hsmall : ∀ τ : L ≃ₐ[F] L, τ ∉ W.decompositionSubgroup F → W.valuation (τ x) < 1) :
    W.valuation (δ x - x) < 1 := by
  classical
  have hxW : ∀ σ : L ≃ₐ[F] L, σ x ∈ W := fun σ =>
    mem_of_isIntegral hW (hxi.map ((σ : L →ₐ[F] L).restrictScalars A))
  have hxW0 : x ∈ W := mem_of_isIntegral hW hxi
  have hfix : ∀ τ ∈ W.decompositionSubgroup F ⊓ K.fixingSubgroup, τ x = x :=
    (mem_fixedField_iff _ _).1 hxE
  obtain ⟨NL, hNL⟩ : ∃ p : L[X], p = ∏ τ : K.fixingSubgroup, (X - C ((τ : L ≃ₐ[F] L) x)) :=
    ⟨_, rfl⟩
  have hcK : ∀ i, NL.coeff i ∈ K := fun i => by
    rw [hNL]
    exact (coeff_prod_fixingSubgroup_mem K hxi i).1
  have hci : ∀ i, IsIntegral A (NL.coeff i) := fun i => by
    rw [hNL]
    exact (coeff_prod_fixingSubgroup_mem K hxi i).2
  have heval0 : NL.eval x = 0 := by
    rw [hNL, eval_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ (1 : K.fixingSubgroup)) ?_
    rw [eval_sub, eval_X, eval_C]
    exact sub_self x
  have hlt : W.valuation (NL.eval (δ x)) < 1 := by
    have h1 : NL.eval (δ x) - δ (NL.eval x) = ∑ i ∈ Finset.range (NL.natDegree + 1),
        (NL.coeff i - δ (NL.coeff i)) * (δ x) ^ i := by
      rw [eval_eq_sum_range, eval_eq_sum_range, map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_pow]
      ring
    rw [heval0, map_zero, sub_zero] at h1
    rw [h1]
    refine W.valuation.map_sum_lt one_ne_zero fun i _ => ?_
    have hc := hδ _ (hcK i) (hci i)
    rw [Valuation.map_sub_swap] at hc
    rw [map_mul, map_pow]
    exact lt_of_le_of_lt
      (mul_le_of_le_one_right' (pow_le_one' ((W.valuation_le_one_iff _).2 (hxW δ)) i)) hc
  by_contra hne
  have hd1 : W.valuation (δ x - x) = 1 :=
    le_antisymm ((W.valuation_le_one_iff _).2 (sub_mem (hxW δ) hxW0)) (not_lt.1 hne)
  have hδx1 : W.valuation (δ x) = 1 := by
    refine le_antisymm ((W.valuation_le_one_iff _).2 (hxW δ)) (not_lt.1 fun h => hne ?_)
    have hx1 := (valuation_apply_lt_one_iff F
      (apply_mem_iff_of_mem_decompositionSubgroup hδD) x).1 h
    exact (Valuation.map_sub _ _ _).trans_lt (max_lt h hx1)
  have hprod : W.valuation (NL.eval (δ x)) = 1 := by
    rw [hNL, eval_prod, map_prod]
    refine Finset.prod_eq_one fun τ _ => ?_
    rw [eval_sub, eval_X, eval_C]
    by_cases hτD : (τ : L ≃ₐ[F] L) ∈ W.decompositionSubgroup F
    · rw [hfix _ (Subgroup.mem_inf.2 ⟨hτD, τ.2⟩)]
      exact hd1
    · have hlt' : W.valuation ((τ : L ≃ₐ[F] L) x) < W.valuation (δ x) := by
        rw [hδx1]
        exact hsmall _ hτD
      exact (Valuation.map_sub_eq_of_lt_left _ hlt').trans hδx1
  rw [hprod] at hlt
  exact lt_irrefl _ hlt

/-- Let `K` be an intermediate field of `L/F`, let `H` be its fixing group, and let `E` be the fixed field of `D ∩ H`, where `D` is the decomposition group of `W`. Let `δ ∈ D`, and assume that `w(δ y - y) < 1` for each `y ∈ K` that is integral over `A = W ∩ F`. Then `w(δ a - a) < 1` for each `a ∈ E ∩ W`.

For an integral `b ∈ E`, apply `Singularity.valuation_sub_lt_one_of_isIntegral_of_forall_lt` to `x = e b`, where `e` is the element of `Singularity.exists_mem_fixedField_decompositionSubgroup`. For a general `a ∈ E ∩ W`, take `u ∈ E` with `w(u) = 1` such that `u` and `u a` are integral. -/
theorem valuation_sub_lt_one_of_mem_fixedField {W : ValuationSubring L}
    (hW : W.comap (algebraMap F L) = A) (K : IntermediateField F L) {δ : L ≃ₐ[F] L}
    (hδD : δ ∈ W.decompositionSubgroup F)
    (hδ : ∀ y ∈ K, IsIntegral A y → W.valuation (δ y - y) < 1) {a : L}
    (ha : a ∈ fixedField (W.decompositionSubgroup F ⊓ K.fixingSubgroup)) (haW : a ∈ W) :
    W.valuation (δ a - a) < 1 := by
  classical
  obtain ⟨e, heD, hec, he1, heσ⟩ := exists_mem_fixedField_decompositionSubgroup (K := F) W
  have hei : IsIntegral A e := isIntegral_of_coeff_minpoly_mem hW hec
  have hev : W.valuation e = 1 := by
    have : e = (e - 1) + 1 := by ring
    rw [this, Valuation.map_add_eq_of_lt_right _ (by rwa [map_one]), map_one]
  have hδe : δ e = e := (mem_fixedField_iff _ _).1 heD δ hδD
  -- The case of an integral element `b`.
  have hint' : ∀ b : L, IsIntegral A b →
      b ∈ fixedField (W.decompositionSubgroup F ⊓ K.fixingSubgroup) →
      W.valuation (δ b - b) < 1 := by
    intro b hbi hbE
    have heE : e ∈ fixedField (W.decompositionSubgroup F ⊓ K.fixingSubgroup) :=
      (mem_fixedField_iff _ _).2 fun τ hτ => (mem_fixedField_iff _ _).1 heD τ
        (Subgroup.mem_inf.1 hτ).1
    have h := valuation_sub_lt_one_of_isIntegral_of_forall_lt hW K hδD hδ (hei.mul hbi)
        (mul_mem heE hbE) fun τ hτ => by
      have hτb : W.valuation (τ b) ≤ 1 := (W.valuation_le_one_iff _).2
        (mem_of_isIntegral hW (hbi.map ((τ : L →ₐ[F] L).restrictScalars A)))
      rw [map_mul, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' hτb) (heσ τ hτ)
    rwa [map_mul, hδe, ← mul_sub, map_mul, hev, one_mul] at h
  -- The general case.
  obtain ⟨u, huE, hui, huai, hu1⟩ := exists_isIntegral_mul_eq_one_of_mem hW
    (fixedField (W.decompositionSubgroup F ⊓ K.fixingSubgroup)) ha haW
  have h1 := hint' u hui huE
  have h2 := hint' (u * a) huai (mul_mem huE ha)
  have hδu : W.valuation (δ u) = 1 := by
    have hlt : W.valuation (δ u - u) < W.valuation u := by
      rw [hu1]
      exact h1
    have : δ u = (δ u - u) + u := by ring
    rw [this, Valuation.map_add_eq_of_lt_right _ hlt, hu1]
  have key : δ u * (δ a - a) = (δ (u * a) - u * a) - a * (δ u - u) := by
    rw [map_mul]
    ring
  have hlt : W.valuation (δ u * (δ a - a)) < 1 := by
    rw [key]
    refine (Valuation.map_sub _ _ _).trans_lt (max_lt h2 ?_)
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' ((W.valuation_le_one_iff a).2 haW)) h1
  rwa [map_mul, hδu, one_mul] at hlt

omit [IsGalois F L] in
/-- Let `H` be a subgroup of `Gal(L/F)`, let `D` be the decomposition group of `W`, and let `E` be the fixed field of `D ∩ H`. Let `δ ∈ D` act trivially on the residue field of `W ∩ E`, that is, `w(δ a - a) < 1` for each `a ∈ E ∩ W`. Then there is `τ ∈ D ∩ H` such that `τ⁻¹ δ` lies in the inertia group of `W`.

The group `D` acts on the valuation ring `B` of `W`. The automorphism of the residue field of `W` induced by `δ` fixes the residue field of `W ∩ E`. By the theory of invariants (`Ideal.Quotient.stabilizerHom_surjective`), it is induced by an element `τ` of `D ∩ H`. -/
theorem exists_mem_inf_inv_mul_mem_inertiaGroup (W : ValuationSubring L)
    (H : Subgroup (L ≃ₐ[F] L)) {δ : L ≃ₐ[F] L} (hδD : δ ∈ W.decompositionSubgroup F)
    (hδ : ∀ a ∈ fixedField (W.decompositionSubgroup F ⊓ H), a ∈ W →
      W.valuation (δ a - a) < 1) :
    ∃ τ ∈ W.decompositionSubgroup F ⊓ H, τ⁻¹ * δ ∈ inertiaGroup F W := by
  classical
  set D := W.decompositionSubgroup F with hD
  set E := fixedField (D ⊓ H) with hE
  set vF := W.valuation.comap (algebraMap F L) with hvF
  set vE := W.valuation.comap (algebraMap E L) with hvE
  set B := W.valuation.valuationSubring with hB
  set A₀ := vF.valuationSubring with hA₀
  set A₁ := vE.valuationSubring with hA₁
  have hmemB : ∀ x : L, x ∈ B ↔ x ∈ W := fun x =>
    (Valuation.mem_valuationSubring_iff _ _).trans (W.valuation_le_one_iff x)
  have hBσ : ∀ (σ : D) (b : B), (σ : L ≃ₐ[F] L) b ∈ B := fun σ b =>
    (hmemB _).2 ((apply_mem_iff_of_mem_decompositionSubgroup σ.2 b).2 ((hmemB b).1 b.2))
  let _ : MulSemiringAction D B :=
    { smul := fun σ b => ⟨(σ : L ≃ₐ[F] L) b, hBσ σ b⟩
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl
      smul_zero := fun σ => Subtype.ext (map_zero (σ : L ≃ₐ[F] L))
      smul_add := fun σ a b => Subtype.ext (map_add (σ : L ≃ₐ[F] L) (a : L) b)
      smul_one := fun σ => Subtype.ext (map_one (σ : L ≃ₐ[F] L))
      smul_mul := fun σ a b => Subtype.ext (map_mul (σ : L ≃ₐ[F] L) (a : L) b) }
  set M : Subgroup D := H.comap D.subtype with hM
  have hQ : ∀ b : B, b ∈ maximalIdeal B ↔ W.valuation b < 1 :=
    mem_maximalIdeal_valuationSubring_iff W.valuation
  have : SMulCommClass D A₀ B := ⟨fun σ a b => by
    rw [Algebra.smul_def, Algebra.smul_def, smul_mul']
    congr 1
    exact Subtype.ext ((σ : L ≃ₐ[F] L).commutes (a : F))⟩
  have : SMulCommClass M A₁ B := ⟨fun σ a b => by
    rw [Algebra.smul_def, Algebra.smul_def, smul_mul']
    congr 1
    exact Subtype.ext ((mem_fixedField_iff _ _).1 (a : E).2 _
      (Subgroup.mem_inf.2 ⟨(σ : D).2, Subgroup.mem_comap.1 σ.2⟩))⟩
  have : Algebra.IsInvariant A₁ B M := ⟨fun b hb => by
    have hbE : (b : L) ∈ E := (mem_fixedField_iff _ _).2 fun σ hσ =>
      congrArg Subtype.val (hb ⟨⟨σ, (Subgroup.mem_inf.1 hσ).1⟩,
        Subgroup.mem_comap.2 (Subgroup.mem_inf.1 hσ).2⟩)
    exact ⟨⟨⟨b, hbE⟩, b.2⟩, Subtype.ext rfl⟩⟩
  have hstab : ∀ σ : D, σ ∈ MulAction.stabilizer D (maximalIdeal B) := by
    intro σ
    rw [MulAction.mem_stabilizer_iff, Ideal.pointwise_smul_eq_comap]
    ext b
    rw [Ideal.mem_comap, hQ, hQ]
    exact valuation_apply_lt_one_iff F (apply_mem_iff_of_mem_decompositionSubgroup (σ⁻¹).2) b
  set δ' : MulAction.stabilizer D (maximalIdeal B) := ⟨⟨δ, hδD⟩, hstab _⟩ with hδ'
  set ψ := Ideal.Quotient.stabilizerHom (maximalIdeal B) (maximalIdeal A₀) D δ' with hψ
  have hφ : ∀ x : A₁ ⧸ maximalIdeal A₁,
      ψ.toRingEquiv (algebraMap (A₁ ⧸ maximalIdeal A₁) (B ⧸ maximalIdeal B) x) =
        algebraMap (A₁ ⧸ maximalIdeal A₁) (B ⧸ maximalIdeal B) x := by
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk (maximalIdeal B) (δ' • algebraMap A₁ B a) =
      Ideal.Quotient.mk (maximalIdeal B) (algebraMap A₁ B a)
    refine Ideal.Quotient.eq.2 ((hQ _).2 ?_)
    exact hδ _ (a : E).2 ((W.valuation_le_one_iff ((a : E) : L)).1 a.2)
  obtain ⟨⟨⟨⟨τ₀, hτD⟩, hτH⟩, hτs⟩, hτ⟩ := Ideal.Quotient.stabilizerHom_surjective M
    (maximalIdeal A₁) (maximalIdeal B) (AlgEquiv.ofRingEquiv (f := ψ.toRingEquiv) hφ)
  have hτH' : τ₀ ∈ H := Subgroup.mem_comap.1 hτH
  have hτb : ∀ b : B, W.valuation (τ₀ b - δ b) < 1 := by
    intro b
    have h0 := DFunLike.congr_fun hτ (Ideal.Quotient.mk _ b)
    have h1 : Ideal.Quotient.mk (maximalIdeal B) (⟨τ₀ b, hBσ ⟨τ₀, hτD⟩ b⟩ : B) =
        Ideal.Quotient.mk (maximalIdeal B) (⟨δ b, hBσ ⟨δ, hδD⟩ b⟩ : B) := h0
    exact (hQ _).1 (Ideal.Quotient.eq.1 h1)
  have hinv : ∀ x, τ₀⁻¹ x ∈ W ↔ x ∈ W :=
    apply_mem_iff_of_mem_decompositionSubgroup (inv_mem hτD)
  refine ⟨τ₀, Subgroup.mem_inf.2 ⟨hτD, hτH'⟩, (mem_inertiaGroup_iff F).2
    ⟨apply_mem_iff_of_mem_decompositionSubgroup (mul_mem (inv_mem hτD) hδD), fun x hx => ?_⟩⟩
  have e1 : (τ₀⁻¹ * δ) x - x = τ₀⁻¹ (δ x - τ₀ x) := by
    rw [AlgEquiv.mul_apply, map_sub, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
  rw [e1, valuation_apply_lt_one_iff F hinv, Valuation.map_sub_swap]
  exact hτb ⟨x, (hmemB x).2 hx⟩

/-- **Elements of the decomposition group that fix `K` modulo `W`.** Let `K` be an intermediate field of `L/F` whose fixing group `H` contains the inertia group of `W`. Let `δ` be an element of the decomposition group of `W` such that `w(δ y - y) < 1` for each `y ∈ K` that is integral over `A = W ∩ F`. Then `δ ∈ H`.

By `Singularity.valuation_sub_lt_one_of_mem_fixedField` and `Singularity.exists_mem_inf_inv_mul_mem_inertiaGroup`, there is `τ ∈ H` with `τ⁻¹ δ` in the inertia group, so `δ = τ (τ⁻¹ δ) ∈ H`. -/
theorem mem_fixingSubgroup_of_valuation_sub_lt_one {W : ValuationSubring L}
    (hW : W.comap (algebraMap F L) = A) (K : IntermediateField F L)
    (hK : inertiaGroup F W ≤ K.fixingSubgroup) {δ : L ≃ₐ[F] L}
    (hδD : δ ∈ W.decompositionSubgroup F)
    (hδ : ∀ y ∈ K, IsIntegral A y → W.valuation (δ y - y) < 1) :
    δ ∈ K.fixingSubgroup := by
  obtain ⟨τ, hτ, hτδ⟩ := exists_mem_inf_inv_mul_mem_inertiaGroup W K.fixingSubgroup hδD
    fun a ha haW => valuation_sub_lt_one_of_mem_fixedField hW K hδD hδ ha haW
  have := mul_mem (Subgroup.mem_inf.1 hτ).2 (hK hτδ)
  rwa [mul_inv_cancel_left] at this

end Galois

section Avoid

/-- **Avoiding finitely many proper subalgebras.** Let `V/k` be a finite field extension and let `S i` be finitely many proper subalgebras. Then there is a nonzero `t ∈ V` that lies in none of them. Over an infinite field, a vector space is not a finite union of proper subspaces. Over a finite field, a generator of the cyclic group `Vˣ` generates `V` as an algebra. -/
theorem exists_ne_zero_forall_notMem_subalgebra {k V ι : Type*} [Field k] [Field V]
    [Algebra k V] [FiniteDimensional k V] [Finite ι] (S : ι → Subalgebra k V)
    (hS : ∀ i, S i ≠ ⊤) : ∃ t : V, t ≠ 0 ∧ ∀ i, t ∉ S i := by
  classical
  rcases finite_or_infinite k with hk | hk
  · haveI : Finite V := Module.finite_of_finite k
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Vˣ)
    refine ⟨(g : V), g.ne_zero, fun i hi => hS i ?_⟩
    rw [eq_top_iff]
    intro x _
    by_cases hx : x = 0
    · rw [hx]
      exact zero_mem _
    · obtain ⟨n, hn : g ^ n = Units.mk0 x hx⟩ := mem_powers_iff_mem_zpowers.mpr (hg (Units.mk0 x hx))
      have hxg : x = (g : V) ^ n := by
        rw [← Units.val_pow_eq_pow_val, hn, Units.val_mk0]
      rw [hxg]
      exact pow_mem hi n
  · haveI := hk
    by_contra h
    push Not at h
    let p : Option ι → Submodule k V := fun o => o.elim ⊥ fun i => Subalgebra.toSubmodule (S i)
    have hcov : ⋃ o, (p o : Set V) = Set.univ := by
      refine Set.eq_univ_of_forall fun t => Set.mem_iUnion.2 ?_
      by_cases ht : t = 0
      · refine ⟨none, ?_⟩
        rw [ht]
        exact (p none).zero_mem
      · obtain ⟨i, hi⟩ := h t ht
        exact ⟨some i, hi⟩
    obtain ⟨o, ho⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ hcov
    cases o with
    | none => exact (bot_ne_top : (⊥ : Submodule k V) ≠ ⊤) ho
    | some i => exact hS i ((Algebra.toSubmodule_eq_top (S := S i)).1 ho)

end Avoid

section Generator

variable {F L : Type*} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L] [IsGalois F L]
  {A : ValuationSubring F} [Algebra A L] [IsScalarTower A F L]

/-- **An integral element of `K` that separates `K` from its conjugates modulo `W`.** Let `K` be an intermediate field of `L/F` whose fixing group `H` contains the inertia group of `W`. Then there is an element `x ∈ K` that is integral over `A = W ∩ F`, with `w(x) = 1` and `w(δ x - x) = 1` for each element `δ ∉ H` of the decomposition group of `W`.

For each such `δ`, the residues of the integral elements `y` of `K ∩ W` with `w(δ y - y) < 1` form a subalgebra of the residue extension of `W ∩ K` over `W ∩ F`. It is proper by `Singularity.mem_fixingSubgroup_of_valuation_sub_lt_one`. Each residue is the residue of an integral element, by `Singularity.exists_isIntegral_mul_eq_one_of_mem`. Take `x` with a nonzero residue outside these subalgebras (`Singularity.exists_ne_zero_forall_notMem_subalgebra`). -/
theorem exists_isIntegral_valuation_sub_eq_one {W : ValuationSubring L}
    (hW : W.comap (algebraMap F L) = A) (K : IntermediateField F L)
    (hK : inertiaGroup F W ≤ K.fixingSubgroup) :
    ∃ x ∈ K, IsIntegral A x ∧ W.valuation x = 1 ∧
      ∀ δ ∈ W.decompositionSubgroup F, δ ∉ K.fixingSubgroup → W.valuation (δ x - x) = 1 := by
  classical
  set vF := W.valuation.comap (algebraMap F L) with hvF
  set vK := W.valuation.comap (algebraMap K L) with hvK
  set AF := vF.valuationSubring with hAF
  set AK := vK.valuationSubring with hAK
  haveI : FiniteDimensional (ResidueField AF) (ResidueField AK) :=
    (finiteDimensional_residueField_and_finrank_le vF vK).1
  have hmemAK : ∀ y : AK, ((y : K) : L) ∈ W := fun y =>
    (W.valuation_le_one_iff ((y : K) : L)).1 y.2
  have hres0 : ∀ y : AK, residue AK y = 0 ↔ W.valuation ((y : K) : L) < 1 := fun y =>
    (residue_eq_zero_iff y).trans (mem_maximalIdeal_valuationSubring_iff vK y)
  have hresEq : ∀ y y' : AK, residue AK y = residue AK y' →
      W.valuation (((y : K) : L) - ((y' : K) : L)) < 1 := fun y y' h =>
    (hres0 (y - y')).1 (by rw [map_sub, h, sub_self])
  -- The subalgebras to avoid.
  let S : {δ : L ≃ₐ[F] L // δ ∈ W.decompositionSubgroup F ∧ δ ∉ K.fixingSubgroup} →
      Subalgebra (ResidueField AF) (ResidueField AK) := fun δ =>
    { carrier := {t | ∃ y : AK, residue AK y = t ∧
        W.valuation (δ.1 ((y : K) : L) - ((y : K) : L)) < 1}
      mul_mem' := by
        rintro _ _ ⟨y, rfl, hy⟩ ⟨y', rfl, hy'⟩
        refine ⟨y * y', map_mul _ _ _, ?_⟩
        exact valuation_apply_mul_sub_lt_one (hmemAK y) (hmemAK y') hy hy'
      add_mem' := by
        rintro _ _ ⟨y, rfl, hy⟩ ⟨y', rfl, hy'⟩
        refine ⟨y + y', map_add _ _ _, ?_⟩
        exact valuation_apply_add_sub_lt_one hy hy'
      algebraMap_mem' := by
        intro r
        obtain ⟨a, rfl⟩ := residue_surjective r
        refine ⟨algebraMap AF AK a, rfl, ?_⟩
        have e : (((algebraMap AF AK a : AK) : K) : L) = algebraMap F L (a : F) := rfl
        rw [e, AlgEquiv.commutes, sub_self, map_zero]
        exact zero_lt_one }
  have hSmem : ∀ δ t, t ∈ S δ ↔ ∃ y : AK, residue AK y = t ∧
      W.valuation (δ.1 ((y : K) : L) - ((y : K) : L)) < 1 := fun _ _ => Iff.rfl
  have hS : ∀ δ, S δ ≠ ⊤ := by
    intro δ htop
    refine δ.2.2 (mem_fixingSubgroup_of_valuation_sub_lt_one hW K hK δ.2.1 fun y hyK hyi => ?_)
    have hyW : y ∈ W := mem_of_isIntegral hW hyi
    let y' : AK := ⟨⟨y, hyK⟩, (W.valuation_le_one_iff y).2 hyW⟩
    have hmem : residue AK y' ∈ S δ := by
      rw [htop]
      exact Algebra.mem_top
    obtain ⟨z, hz, hzδ⟩ := (hSmem _ _).1 hmem
    have h1 : W.valuation (((z : K) : L) - y) < 1 := hresEq z y' hz
    have h2 : W.valuation (δ.1 (((z : K) : L) - y)) < 1 :=
      (valuation_apply_lt_one_iff F (apply_mem_iff_of_mem_decompositionSubgroup δ.2.1) _).2 h1
    have e : δ.1 y - y = (δ.1 ((z : K) : L) - ((z : K) : L)) - δ.1 (((z : K) : L) - y) +
        (((z : K) : L) - y) := by
      rw [map_sub]
      ring
    rw [e]
    exact (Valuation.map_add _ _ _).trans_lt
      (max_lt ((Valuation.map_sub _ _ _).trans_lt (max_lt hzδ h2)) h1)
  -- The residues of integral elements.
  let R : Subalgebra (ResidueField AF) (ResidueField AK) :=
    { carrier := {t | ∃ y : AK, IsIntegral A ((y : K) : L) ∧ residue AK y = t}
      mul_mem' := by
        rintro _ _ ⟨y, hy, rfl⟩ ⟨y', hy', rfl⟩
        exact ⟨y * y', hy.mul hy', map_mul _ _ _⟩
      add_mem' := by
        rintro _ _ ⟨y, hy, rfl⟩ ⟨y', hy', rfl⟩
        exact ⟨y + y', hy.add hy', map_add _ _ _⟩
      algebraMap_mem' := by
        intro r
        obtain ⟨a, rfl⟩ := residue_surjective r
        have haA : (a : F) ∈ A := by
          rw [← hW]
          exact (W.valuation_le_one_iff (algebraMap F L (a : F))).1 a.2
        refine ⟨algebraMap AF AK a, ?_, rfl⟩
        have e : (((algebraMap AF AK a : AK) : K) : L) = algebraMap A L ⟨(a : F), haA⟩ := by
          rw [IsScalarTower.algebraMap_apply A F L]
          rfl
        rw [e]
        exact isIntegral_algebraMap }
  have hRmem : ∀ t, t ∈ R ↔ ∃ y : AK, IsIntegral A ((y : K) : L) ∧ residue AK y = t :=
    fun _ => Iff.rfl
  have hR : R = ⊤ := by
    rw [eq_top_iff]
    intro t _
    obtain ⟨y, rfl⟩ := residue_surjective t
    obtain ⟨u, huK, hui, huyi, hu1⟩ :=
      exists_isIntegral_mul_eq_one_of_mem hW K (y : K).2 (hmemAK y)
    let u' : AK := ⟨⟨u, huK⟩, (W.valuation_le_one_iff u).2 (mem_of_isIntegral hW hui)⟩
    have hu0 : residue AK u' ≠ 0 := by
      intro h
      have := (hres0 u').1 h
      change W.valuation u < 1 at this
      rw [hu1] at this
      exact lt_irrefl _ this
    have hu'R : residue AK u' ∈ R := (hRmem _).2 ⟨u', hui, rfl⟩
    have huyR : residue AK (u' * y) ∈ R := (hRmem _).2 ⟨u' * y, huyi, rfl⟩
    have hinv : (residue AK u')⁻¹ ∈ R := (Algebra.IsIntegral.isIntegral _).inv_mem hu'R
    have hy : residue AK y = (residue AK u')⁻¹ * residue AK (u' * y) := by
      rw [map_mul, inv_mul_cancel_left₀ hu0]
    rw [hy]
    exact R.mul_mem hinv huyR
  -- The element `x`.
  obtain ⟨t, ht0, htS⟩ := exists_ne_zero_forall_notMem_subalgebra S hS
  have htR : t ∈ R := by
    rw [hR]
    exact Algebra.mem_top
  obtain ⟨y, hyi, rfl⟩ := (hRmem _).1 htR
  refine ⟨((y : K) : L), (y : K).2, hyi, ?_, fun δ hδD hδK => ?_⟩
  · exact le_antisymm ((W.valuation_le_one_iff _).2 (hmemAK y))
      (not_lt.1 fun h => ht0 ((hres0 y).2 h))
  · have hδy : δ ((y : K) : L) ∈ W :=
      (apply_mem_iff_of_mem_decompositionSubgroup hδD _).2 (hmemAK y)
    exact le_antisymm ((W.valuation_le_one_iff _).2 (sub_mem hδy (hmemAK y)))
      (not_lt.1 fun h => htS ⟨δ, hδD, hδK⟩ ((hSmem _ _).2 ⟨y, rfl, h⟩))

/-- Let `K` be an intermediate field of `L/F` with fixing group `H`, and let `z ∈ K` with `w(z - σ z) = 1` for each `σ ∉ H`. Then `F(z) = K`, and `P'(z)` is a unit of `W`, where `P` is the minimal polynomial of `z` over `F`. The roots of `P` other than `z` are the conjugates `σ z` with `σ ∉ H`, and `P'(z)` is the product of the elements `z - σ z`. -/
theorem adjoin_eq_and_valuation_derivative_eq_one {W : ValuationSubring L}
    (K : IntermediateField F L) {z : L} (hzK : z ∈ K)
    (hz : ∀ σ : L ≃ₐ[F] L, σ ∉ K.fixingSubgroup → W.valuation (z - σ z) = 1) :
    F⟮z⟯ = K ∧ W.valuation (aeval z (derivative (minpoly F z))) = 1 := by
  classical
  have hne : ∀ σ : L ≃ₐ[F] L, σ ∉ K.fixingSubgroup → σ z ≠ z := fun σ hσ h => by
    have := hz σ hσ
    rw [h, sub_self, map_zero] at this
    exact zero_ne_one this
  refine ⟨le_antisymm (adjoin_simple_le_iff.2 hzK) ?_, ?_⟩
  · rw [← IsGalois.fixedField_fixingSubgroup F⟮z⟯]
    refine (IntermediateField.le_iff_le _ _).2 fun σ hσ => ?_
    by_contra hσK
    exact hne σ hσK (hσ ⟨z, mem_adjoin_simple_self F z⟩)
  · have hzint : IsIntegral F z := Algebra.IsIntegral.isIntegral z
    set Q := (minpoly F z).map (algebraMap F L) with hQ
    have hQs : Q.Splits := Normal.splits inferInstance z
    have hQm : Q.Monic := (minpoly.monic hzint).map _
    have hQ0 : Q ≠ 0 := hQm.ne_zero
    have hzQ : z ∈ Q.roots := by
      rw [mem_roots hQ0, IsRoot, hQ, eval_map_algebraMap, minpoly.aeval]
    have hnd : Q.roots.Nodup :=
      (nodup_aroots_iff_of_splits (minpoly.ne_zero hzint) hQs).2
        (Algebra.IsSeparable.isSeparable F z)
    have hder : aeval z (derivative (minpoly F z)) = eval z (derivative Q) := by
      rw [hQ, derivative_map, eval_map_algebraMap]
    rw [hder, hQs.eval_root_derivative hQm hzQ, map_multiset_prod, Multiset.map_map]
    refine Multiset.prod_eq_one fun x hx => ?_
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hx
    obtain ⟨hbz, hbQ⟩ := hnd.mem_erase_iff.1 hb
    have hb0 : aeval b (minpoly F z) = 0 := by
      rw [mem_roots hQ0, IsRoot, hQ, eval_map_algebraMap] at hbQ
      exact hbQ
    obtain ⟨σ, hσ⟩ := (isConjRoot_of_aeval_eq_zero hzint hb0).symm.exists_algEquiv
    have hσK : σ ∉ K.fixingSubgroup := fun h => hbz (by
      rw [← hσ]
      exact (IntermediateField.mem_fixingSubgroup_iff K σ).1 h z hzK)
    rw [Function.comp_apply, ← hσ]
    exact hz σ hσK

/-- **An étale generator of a subfield of the inertia field** (Volume 5, Lemma 1.3.3 of the handbook, second part, in its Galois form). Let `L/F` be a finite Galois extension, let `W` be a valuation subring of `L`, and let `K` be an intermediate field of `L/F` that is contained in the inertia field of `W`. Then there is an element `z ∈ K ∩ W` with `F(z) = K`, such that the coefficients of the minimal polynomial `P` of `z` over `F` lie in `W` and `P'(z)` is a unit of `W`.

Let `x` be the element of `Singularity.exists_isIntegral_valuation_sub_eq_one`, let `e` be the element of `Singularity.exists_mem_fixedField_decompositionSubgroup`, and let `e_K = 1 - ∏_{h ∈ H} h(1 - e)`, where `H` is the fixing group of `K`. Then `e_K ∈ K`, `w(e_K - 1) < 1`, and `w(σ e_K) < 1` if `σ H` does not meet the decomposition group `D`. Let `z = e_K x`. For `σ ∉ H`, either `σ h ∈ D` for some `h ∈ H`, and then `w(z - σ z) = w(x - σ h x) = 1`, or `w(σ z) < 1 = w(z)`. So `Singularity.adjoin_eq_and_valuation_derivative_eq_one` applies. -/
theorem exists_etaleGenerator_of_le_inertiaField (W : ValuationSubring L)
    (K : IntermediateField F L) (hK : K ≤ inertiaField F W) :
    ∃ z ∈ K, z ∈ W ∧ F⟮z⟯ = K ∧ (∀ i, algebraMap F L ((minpoly F z).coeff i) ∈ W) ∧
      W.valuation (aeval z (derivative (minpoly F z))) = 1 := by
  classical
  set A := W.comap (algebraMap F L) with hA
  letI : Algebra A L := ((algebraMap F L).comp (algebraMap A F)).toAlgebra
  haveI : IsScalarTower A F L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hW : W.comap (algebraMap F L) = A := rfl
  have hIH : inertiaGroup F W ≤ K.fixingSubgroup :=
    (IntermediateField.le_iff_le (inertiaGroup F W) K).1 hK
  obtain ⟨x, hxK, hxi, hx1, hxδ⟩ := exists_isIntegral_valuation_sub_eq_one hW K hIH
  obtain ⟨e, heD, hec, he1, heσ⟩ := exists_mem_fixedField_decompositionSubgroup (K := F) W
  have hei : IsIntegral A e := isIntegral_of_coeff_minpoly_mem hW hec
  have hσi : ∀ (σ : L ≃ₐ[F] L) (y : L), IsIntegral A y → IsIntegral A (σ y) := fun σ y hy =>
    hy.map ((σ : L →ₐ[F] L).restrictScalars A)
  have hσW : ∀ (σ : L ≃ₐ[F] L) (y : L), IsIntegral A y → σ y ∈ W := fun σ y hy =>
    mem_of_isIntegral hW (hσi σ y hy)
  have hxW : x ∈ W := mem_of_isIntegral hW hxi
  -- The element `e_K`.
  obtain ⟨eK, heK⟩ : ∃ y : L, y = 1 - ∏ h : K.fixingSubgroup, (h : L ≃ₐ[F] L) (1 - e) :=
    ⟨_, rfl⟩
  have heKK : eK ∈ K := by
    have hfix : eK ∈ fixedField K.fixingSubgroup := by
      rw [mem_fixedField_iff]
      intro g hg
      rw [heK, map_sub, map_one, map_prod]
      congr 1
      exact Fintype.prod_equiv (Equiv.mulLeft ⟨g, hg⟩) _ _ fun _ => rfl
    rwa [IsGalois.fixedField_fixingSubgroup] at hfix
  have heKi : IsIntegral A eK := by
    rw [heK]
    exact isIntegral_one.sub (IsIntegral.prod _ fun h _ => hσi _ _ (isIntegral_one.sub hei))
  have heK1 : W.valuation (eK - 1) < 1 := by
    have h0 : eK - 1 = -∏ h : K.fixingSubgroup, (h : L ≃ₐ[F] L) (1 - e) := by
      rw [heK]
      ring
    rw [h0, Valuation.map_neg,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (1 : K.fixingSubgroup)), map_mul]
    have hrest : ∏ h ∈ Finset.univ.erase (1 : K.fixingSubgroup), (h : L ≃ₐ[F] L) (1 - e) ∈ W :=
      prod_mem fun h _ => hσW _ _ (isIntegral_one.sub hei)
    refine lt_of_le_of_lt (mul_le_of_le_one_right' ((W.valuation_le_one_iff _).2 hrest)) ?_
    show W.valuation (1 - e) < 1
    rw [Valuation.map_sub_swap]
    exact he1
  have heKσ : ∀ σ : L ≃ₐ[F] L, (∀ h ∈ K.fixingSubgroup, σ * h ∉ W.decompositionSubgroup F) →
      W.valuation (σ eK) < 1 := by
    intro σ hσ
    have h0 : σ eK = -(∏ h : K.fixingSubgroup, σ ((h : L ≃ₐ[F] L) (1 - e)) - 1) := by
      rw [heK, map_sub, map_one, map_prod]
      ring
    rw [h0, Valuation.map_neg]
    refine valuation_prod_sub_one_lt_one W _ _ fun h _ => ?_
    have hh := heσ (σ * h) (hσ h h.2)
    have e2 : σ ((h : L ≃ₐ[F] L) (1 - e)) - 1 = -((σ * h) e) := by
      simp only [map_sub, map_one, AlgEquiv.mul_apply]
      ring
    rw [e2, Valuation.map_neg]
    exact hh
  -- The element `z`.
  obtain ⟨z, hz⟩ : ∃ y : L, y = eK * x := ⟨_, rfl⟩
  have hzK : z ∈ K := by
    rw [hz]
    exact mul_mem heKK hxK
  have hzi : IsIntegral A z := by
    rw [hz]
    exact heKi.mul hxi
  have hzx : W.valuation (z - x) < 1 := by
    have h0 : z - x = (eK - 1) * x := by
      rw [hz]
      ring
    rw [h0, map_mul, hx1, mul_one]
    exact heK1
  have hz1 : W.valuation z = 1 := by
    have hlt : W.valuation (z - x) < W.valuation x := by
      rw [hx1]
      exact hzx
    have h0 : z = (z - x) + x := by ring
    rw [h0, Valuation.map_add_eq_of_lt_right _ hlt, hx1]
  have hdiff : ∀ σ : L ≃ₐ[F] L, σ ∉ K.fixingSubgroup → W.valuation (z - σ z) = 1 := by
    intro σ hσH
    by_cases hex : ∃ h ∈ K.fixingSubgroup, σ * h ∈ W.decompositionSubgroup F
    · obtain ⟨h, hhH, hδD⟩ := hex
      have hhz : h z = z := (IntermediateField.mem_fixingSubgroup_iff K h).1 hhH z hzK
      have hσz : σ z = (σ * h) z := by
        rw [AlgEquiv.mul_apply, hhz]
      have hδH : σ * h ∉ K.fixingSubgroup := fun hmem => hσH (by
        have := mul_mem hmem (inv_mem hhH)
        rwa [mul_inv_cancel_right] at this)
      have hxδ1 := hxδ (σ * h) hδD hδH
      have hδeK : W.valuation ((σ * h) eK - 1) < 1 := by
        have := (valuation_apply_lt_one_iff F (apply_mem_iff_of_mem_decompositionSubgroup hδD)
          (eK - 1)).2 heK1
        rwa [map_sub, map_one] at this
      have hδx : (σ * h) x ∈ W := hσW _ _ hxi
      have hsmall : W.valuation (((σ * h) eK - 1) * (σ * h) x - (eK - 1) * x) < 1 := by
        refine (Valuation.map_sub _ _ _).trans_lt (max_lt ?_ ?_)
        · rw [map_mul]
          exact lt_of_le_of_lt (mul_le_of_le_one_right' ((W.valuation_le_one_iff _).2 hδx)) hδeK
        · rw [map_mul]
          exact lt_of_le_of_lt (mul_le_of_le_one_right' ((W.valuation_le_one_iff _).2 hxW)) heK1
      have hsum : (σ * h) z - z =
          (((σ * h) eK - 1) * (σ * h) x - (eK - 1) * x) + ((σ * h) x - x) := by
        rw [hz, map_mul]
        ring
      have hlt : W.valuation (((σ * h) eK - 1) * (σ * h) x - (eK - 1) * x) <
          W.valuation ((σ * h) x - x) := by
        rw [hxδ1]
        exact hsmall
      rw [hσz, Valuation.map_sub_swap, hsum, Valuation.map_add_eq_of_lt_right _ hlt]
      exact hxδ1
    · push Not at hex
      have h1 := heKσ σ hex
      have hσx : σ x ∈ W := hσW _ _ hxi
      have hσzlt : W.valuation (σ z) < W.valuation z := by
        rw [hz1, hz, map_mul, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' ((W.valuation_le_one_iff _).2 hσx)) h1
      exact (Valuation.map_sub_eq_of_lt_left _ hσzlt).trans hz1
  obtain ⟨hzF, hd⟩ := adjoin_eq_and_valuation_derivative_eq_one K hzK hdiff
  refine ⟨z, hzK, mem_of_isIntegral hW hzi, hzF, fun i => ?_, hd⟩
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' F hzi, coeff_map]
  exact ((minpoly A z).coeff i).2

end Generator

section Uniformization

attribute [local instance] isScalarTower_intermediateField

variable {k F L : Type*} [Field k] [Field F] [Field L] [Algebra k F] [Algebra k L] [Algebra F L]
  [IsScalarTower k F L] [FiniteDimensional F L] [IsGalois F L]

/-- **Local uniformization goes up to a subfield of the inertia field** (Volume 5, Lemma 1.3.3 of the handbook, with several extensions, in its Galois form). Let `L/F` be a finite Galois extension of extensions of `k`, let `W` be a valuation subring of `L`, and let `K` be an intermediate field of `L/F` that is contained in the inertia field of `W`. If `W ∩ F` has local uniformization over `k`, then `W ∩ K` has local uniformization over `k`. The étale generator of `Singularity.exists_etaleGenerator_of_le_inertiaField` lifts it. -/
theorem hasLocalUniformization_of_le_inertiaField (W : ValuationSubring L)
    (K : IntermediateField F L) (hK : K ≤ inertiaField F W)
    (h : HasLocalUniformization k (W.comap (algebraMap F L))) :
    HasLocalUniformization k (W.comap (algebraMap K L)) := by
  obtain ⟨z, -, hz, hzF, hc, hd⟩ := exists_etaleGenerator_of_le_inertiaField W K hK
  exact hasLocalUniformization_of_etaleGenerator_of_intermediateField hz hzF hc hd h

end Uniformization

end Singularity
