/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.Polynomial.Identities
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Norm.Transitivity
import Singularity.Valuation.DecompositionField
import Singularity.Valuation.KrasnerValuation

/-!
# Valuations over a henselian field: invariance and uniqueness

Let `L/K` be a finite Galois extension of fields and let `W` be a valuation subring of `L`. Put `A = W ∩ K`. This file proves that if `A` is a henselian local ring, then each `K`-automorphism of `L` maps `W` onto `W`, the valuation of `W` does not change under the `K`-automorphisms of `L`, and `W` is the only valuation subring of `L` over `A`. This is the Galois case of the uniqueness of the extension of a henselian valuation (input I2 of the Lean plan for Target T1 of the milestone S10). It discharges the invariance hypothesis of `Singularity.krasner_of_valuation_invariant`.

The henselian property is the property `HenselianLocalRing` of Mathlib for the valuation ring `A`. Each monic polynomial over `A` with a simple root modulo the maximal ideal has a root in `A` that lifts it. This is the usual definition of a henselian valued field.

## Main results

* `Singularity.decompositionSubgroup_eq_top_of_henselian`: if `W ∩ K` is henselian, then the decomposition group of `W` is the whole group `Gal(L/K)`.
* `Singularity.valuation_apply_eq_of_henselian`: for a valuation `v` of `L` whose valuation ring over `K` is henselian, `v (σ x) = v x` for each `K`-automorphism `σ` of `L` and each `x ∈ L`.
* `Singularity.valuationSubring_eq_of_henselian`: if `W ∩ K` is henselian and `W'` is a valuation subring of `L` with `W' ∩ K = W ∩ K`, then `W' = W`.
* `Singularity.krasner_of_henselian` and `Singularity.mem_range_of_henselian`: Krasner's lemma and its dense form for a finite Galois extension of a henselian field.
* `Singularity.valuation_aeval_eq_of_isConjRoot`: let `Ω` be a field with a valuation `w`, let `E` be a subfield whose valuation ring is henselian, and let `x, x' ∈ Ω` be conjugate over `E`, with `x` separable over `E` and the minimal polynomial of `x` split in `Ω`. Then `w (p(x')) = w (p(x))` for each `p ∈ E[X]`.

## The proof

Let `D` be the decomposition group of `W`. Suppose that `D ≠ Gal(L/K)`. By `Singularity.exists_mem_fixedField_decompositionSubgroup` and `Singularity.isEtaleGenerator_decompositionField` there is `z ∈ W` with `w(z - 1) < 1` and `w(σ z) < 1` for each `σ ∉ D`, such that the minimal polynomial `P` of `z` has its coefficients in `A` and `P'(z)` is a unit of `W`. Then `P(1)` is in the maximal ideal of `A` and `P'(1)` is a unit of `A`, because `P(1) - P(z)` and `P'(1) - P'(z)` are multiples of `1 - z` in `W`. The henselian property gives a root of `P` in `K`. The polynomial `P` is irreducible, so it has degree `1` and `z ∈ K`. Then `σ z = z` for each `σ`, and `w(σ z) = w(z) = 1` for `σ ∉ D`. This is a contradiction.

So each `σ` maps `W` onto `W`. Then `v(σ a) ≤ v(σ b)` if and only if `v a ≤ v b`. Let `σ^n = 1` with `n ≥ 1`. If `v(σ x) < v x`, then `v(σ^(k+1) x) < v(σ^k x)` for each `k`, and `v x = v(σ^n x) < v x`. The case `v(σ x) > v x` is the same. So `v(σ x) = v x`.

For the uniqueness, let `W' ≠ W` with `W' ∩ K = A`. The ring `W' ∩ K` is also henselian, so the `K`-automorphisms keep `W` and `W'`. By `Singularity.exists_isIntegral_sub_one_of_ne` there is `a` with `w(a - 1) < 1` and `w'(a) < 1`. The norm `N = ∏ σ a` of `a` is in `K`, with `w(N - 1) < 1` and `w'(N) = w'(a)^n < 1`. But `w` and `w'` agree on `K` up to equivalence. This is a contradiction.

For the last result, let `M` be the subfield of `Ω` generated over `E` by the roots of the minimal polynomial of `x`. Then `M/E` is finite and Galois, and an automorphism of `M/E` maps `x` to `x'`.

## What is not proved

* The henselization of a valued field (input I1) is not constructed. The file `Singularity.Valuation.T1SwapHensel` states its universal property as a hypothesis structure.
* The uniqueness is proved for a finite Galois extension. The passage to a finite extension that is not Galois, or to an infinite algebraic extension, is not proved.
* The converse (a field with a unique extension of its valuation to each finite Galois extension is henselian) is not proved.
* Local uniformization in characteristic `p` in dimension 4 or more is open. This file does not prove it.

## References

* O. Endler, *Valuation Theory*, Section 17 (henselian fields).
* A. J. Engler and A. Prestel, *Valued Fields*, Section 4.1.
* Mathlib, `Mathlib.RingTheory.Henselian` (henselian local rings).
-/

namespace Singularity

open Polynomial IsLocalRing IntermediateField

section Values

variable {K L : Type*} [Field K] [Field L]

/-- **A polynomial over `W` is `1`-Lipschitz on `W`.** Let `g ∈ L[X]` have its coefficients in `W`, and let `x, y ∈ W`. Then `w (g(x) - g(y)) ≤ w (x - y)`. -/
theorem valuation_eval_sub_eval_le_of_coeff_mem (W : ValuationSubring L) (g : L[X])
    (hg : ∀ i, g.coeff i ∈ W) {x y : L} (hx : x ∈ W) (hy : y ∈ W) :
    W.valuation (g.eval x - g.eval y) ≤ W.valuation (x - y) := by
  obtain ⟨q, hq⟩ : g ∈ lifts (algebraMap W L) :=
    (lifts_iff_coeff_lifts g).2 fun n => ⟨⟨_, hg n⟩, rfl⟩
  have ev : ∀ z : W, g.eval (z : L) = ((q.eval z : W) : L) := fun z => by
    rw [← hq, coe_mapRingHom, eval_map]
    exact eval₂_at_apply (algebraMap W L) z
  obtain ⟨s, hs⟩ := evalSubFactor q ⟨x, hx⟩ ⟨y, hy⟩
  have key : g.eval x - g.eval y = (s : L) * (x - y) := by
    have h : ((q.eval ⟨x, hx⟩ - q.eval ⟨y, hy⟩ : W) : L) =
        ((s * (⟨x, hx⟩ - ⟨y, hy⟩) : W) : L) := congrArg Subtype.val hs
    push_cast at h
    rw [show x = ((⟨x, hx⟩ : W) : L) from rfl, show y = ((⟨y, hy⟩ : W) : L) from rfl, ev, ev]
    exact h
  rw [key, map_mul]
  exact mul_le_of_le_one_left' ((W.valuation_le_one_iff _).2 s.2)

end Values

section Galois

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

/-- **The decomposition group over a henselian field is the whole group.** Let `L/K` be a finite Galois extension and let `W` be a valuation subring of `L` such that `W ∩ K` is a henselian local ring. Then each `K`-automorphism of `L` maps `W` onto `W`. -/
theorem decompositionSubgroup_eq_top_of_henselian (W : ValuationSubring L)
    [hH : HenselianLocalRing (W.comap (algebraMap K L))] : W.decompositionSubgroup K = ⊤ := by
  classical
  set A := W.comap (algebraMap K L) with hA
  by_contra hne
  obtain ⟨σ₀, hσ₀⟩ : ∃ σ, σ ∉ W.decompositionSubgroup K := by
    by_contra h
    push Not at h
    exact hne (eq_top_iff.2 fun σ _ => h σ)
  obtain ⟨z, hzD, hc, hz1, hzσ⟩ := exists_mem_fixedField_decompositionSubgroup (K := K) W
  obtain ⟨hzW, -, hd⟩ := isEtaleGenerator_decompositionField hzD hz1 hzσ
  have hzi : IsIntegral K z := Algebra.IsIntegral.isIntegral z
  set P := minpoly K z with hP
  -- The coefficients of `P` are in `A`, so `P` is the image of a monic `Q ∈ A[X]`.
  obtain ⟨Q, hQmap, -, hQmon⟩ := lifts_and_degree_eq_and_monic
    ((lifts_iff_coeff_lifts (f := algebraMap A K) P).2 fun n => ⟨⟨_, hc n⟩, rfl⟩) (minpoly.monic hzi)
  have hQev : ∀ (R : A[X]) (b : A), ((R.eval b : A) : K) = (R.map (algebraMap A K)).eval (b : K) :=
    fun R b => (eval₂_at_apply (algebraMap A K) b).symm.trans (by rw [eval_map]; rfl)
  -- The image `PL` of `P` in `L[X]` and its derivative have their coefficients in `W`.
  set PL := P.map (algebraMap K L) with hPL
  have hPLc : ∀ i, PL.coeff i ∈ W := fun i => by rw [hPL, coeff_map]; exact hc i
  have hdPLc : ∀ i, (derivative PL).coeff i ∈ W := fun i => by
    rw [coeff_derivative]
    exact mul_mem (hPLc _) (add_mem (natCast_mem W i) (one_mem W))
  have hmapK : ∀ (R : K[X]) (b : K), algebraMap K L (R.eval b) =
      (R.map (algebraMap K L)).eval (algebraMap K L b) := fun R b => by
    rw [eval_map, eval₂_at_apply]
  have h1W : (1 : L) ∈ W := one_mem W
  have hz1' : W.valuation (1 - z) < 1 := by rwa [Valuation.map_sub_swap]
  -- `P(1)` is in the maximal ideal of `A`.
  have hPz : PL.eval z = 0 := by rw [hPL, eval_map_algebraMap, minpoly.aeval]
  have h1 : Q.eval 1 ∈ maximalIdeal A := by
    rw [ValuationSubring.valuation_lt_one_iff, valuation_comap_lt_one_iff, hQev, hQmap,
      Subring.coe_one, hmapK, map_one, ← sub_zero (PL.eval 1), ← hPz]
    exact (valuation_eval_sub_eval_le_of_coeff_mem W PL hPLc h1W hzW).trans_lt hz1'
  -- `P'(1)` is a unit of `A`.
  have hu : IsUnit (Q.derivative.eval 1) := by
    rw [ValuationSubring.valuation_eq_one_iff, valuation_comap_eq_one_iff, hQev, ← derivative_map,
      hQmap, Subring.coe_one, hmapK, map_one, ← derivative_map]
    have hdz : W.valuation ((derivative PL).eval z) = 1 := by
      rw [hPL, derivative_map, eval_map_algebraMap]
      exact hd
    have hsmall : W.valuation ((derivative PL).eval 1 - (derivative PL).eval z) <
        W.valuation ((derivative PL).eval z) := by
      rw [hdz]
      exact (valuation_eval_sub_eval_le_of_coeff_mem W _ hdPLc h1W hzW).trans_lt hz1'
    have e : (derivative PL).eval 1 =
        (derivative PL).eval z + ((derivative PL).eval 1 - (derivative PL).eval z) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ hsmall, hdz]
  -- The henselian property gives a root of `P` in `K`.
  obtain ⟨a, ha, -⟩ := hH.is_henselian Q hQmon 1 h1 hu
  have hPa : P.IsRoot (a : K) := by
    rw [IsRoot, ← hQmap, ← hQev, ha.eq_zero]
    rfl
  have hdeg : P.natDegree = 1 :=
    natDegree_eq_of_degree_eq_some (degree_eq_one_of_irreducible_of_root (minpoly.irreducible hzi) hPa)
  obtain ⟨b, rfl⟩ := minpoly.natDegree_eq_one_iff.1 hdeg
  -- Then `σ₀` fixes `z`, but `w(σ₀ z) < 1 = w(z)`.
  have hzv : W.valuation (algebraMap K L b) = 1 := by
    have e : algebraMap K L b = 1 + (algebraMap K L b - 1) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rwa [map_one]), map_one]
  have := hzσ σ₀ hσ₀
  rw [AlgEquiv.commutes, hzv] at this
  exact lt_irrefl _ this

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

/-- **The valuation over a henselian field does not change under the automorphisms.** Let `L/K` be a finite Galois extension and let `v` be a valuation of `L` such that the valuation ring of `v` on `K` is a henselian local ring. Then `v (σ x) = v x` for each `K`-automorphism `σ` of `L` and each `x ∈ L`. This is the invariance hypothesis of `Singularity.krasner_of_valuation_invariant`. -/
theorem valuation_apply_eq_of_henselian (v : Valuation L Γ₀)
    [HenselianLocalRing (v.valuationSubring.comap (algebraMap K L))] (σ : L ≃ₐ[K] L) (x : L) :
    v (σ x) = v x := by
  have hσ : σ ∈ v.valuationSubring.decompositionSubgroup K := by
    rw [decompositionSubgroup_eq_top_of_henselian]
    exact Subgroup.mem_top σ
  have hmem : ∀ y, v (σ y) ≤ 1 ↔ v y ≤ 1 := fun y =>
    apply_mem_iff_of_mem_decompositionSubgroup hσ y
  -- `σ` keeps the order of the values.
  have hle : ∀ a b : L, v (σ a) ≤ v (σ b) ↔ v a ≤ v b := by
    intro a b
    by_cases hb : b = 0
    · subst hb
      simp only [map_zero, le_zero_iff, Valuation.zero_iff, EmbeddingLike.map_eq_zero_iff]
    · have hσb : σ b ≠ 0 := (map_ne_zero_iff σ σ.injective).2 hb
      have h1 : 0 < v (σ b) := zero_lt_iff.2 ((Valuation.ne_zero_iff v).2 hσb)
      have h2 : 0 < v b := zero_lt_iff.2 ((Valuation.ne_zero_iff v).2 hb)
      rw [← div_le_one₀ h1, ← div_le_one₀ h2, ← map_div₀ v, ← map_div₀ v, ← map_div₀ σ, hmem]
  have hlt : ∀ a b : L, v (σ a) < v (σ b) ↔ v a < v b := fun a b => by
    simp only [← not_le, hle]
  -- `σ` has finite order.
  obtain ⟨n, hn, hpow⟩ := (isOfFinOrder_of_finite σ).exists_pow_eq_one
  have hstep : ∀ k : ℕ, (σ ^ (k + 1)) x = σ ((σ ^ k) x) := fun k => by
    rw [pow_succ', AlgEquiv.mul_apply]
  have hfix : (σ ^ n) x = x := by rw [hpow, AlgEquiv.one_apply]
  rcases lt_trichotomy (v (σ x)) (v x) with h | h | h
  · have hanti : StrictAnti fun k : ℕ => v ((σ ^ k) x) := by
      refine strictAnti_nat_of_succ_lt fun k => ?_
      induction k with
      | zero => simpa using h
      | succ k ih =>
        simp only [hstep] at ih ⊢
        exact (hlt _ _).2 ih
    have := hanti hn
    simp only [hfix, pow_zero, AlgEquiv.one_apply] at this
    exact absurd this (lt_irrefl _)
  · exact h
  · have hmono : StrictMono fun k : ℕ => v ((σ ^ k) x) := by
      refine strictMono_nat_of_lt_succ fun k => ?_
      induction k with
      | zero => simpa using h
      | succ k ih =>
        simp only [hstep] at ih ⊢
        exact (hlt _ _).2 ih
    have := hmono hn
    simp only [hfix, pow_zero, AlgEquiv.one_apply] at this
    exact absurd this (lt_irrefl _)

/-- The form of `Singularity.valuation_apply_eq_of_henselian` for a valuation subring `W` of `L`. -/
theorem valuationSubring_valuation_apply_eq (W : ValuationSubring L)
    [HenselianLocalRing (W.comap (algebraMap K L))] (σ : L ≃ₐ[K] L) (x : L) :
    W.valuation (σ x) = W.valuation x := by
  have : HenselianLocalRing (W.valuation.valuationSubring.comap (algebraMap K L)) := by
    rw [ValuationSubring.valuationSubring_valuation]
    infer_instance
  exact valuation_apply_eq_of_henselian W.valuation σ x

/-- **Uniqueness of the extension over a henselian field.** Let `L/K` be a finite Galois extension and let `W` be a valuation subring of `L` such that `W ∩ K` is a henselian local ring. If `W'` is a valuation subring of `L` with `W' ∩ K = W ∩ K`, then `W' = W`. -/
theorem valuationSubring_eq_of_henselian (W W' : ValuationSubring L)
    [HenselianLocalRing (W.comap (algebraMap K L))]
    (h : W'.comap (algebraMap K L) = W.comap (algebraMap K L)) : W' = W := by
  classical
  by_contra hne
  set A := W.comap (algebraMap K L) with hA
  let : Algebra A L := ((algebraMap K L).comp (algebraMap A K)).toAlgebra
  have : IsScalarTower A K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨a, -, ha1, ha⟩ := exists_isIntegral_sub_one_of_ne (A := A) (W₁ := W) (W₂ := W') rfl h
    (Ne.symm hne)
  have : HenselianLocalRing (W'.comap (algebraMap K L)) := by
    rw [h]
    infer_instance
  -- The norm `N` of `a`.
  have hN := Algebra.norm_eq_prod_automorphisms K a
  set N := Algebra.norm K a
  have hN1 : W.valuation (algebraMap K L N - 1) < 1 := by
    rw [hN]
    refine valuation_prod_sub_one_lt_one W Finset.univ _ fun σ _ => ?_
    rw [← map_one σ, ← map_sub, valuationSubring_valuation_apply_eq]
    exact ha1
  have hNv : W.valuation (algebraMap K L N) = 1 := by
    have e : algebraMap K L N = 1 + (algebraMap K L N - 1) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rwa [map_one]), map_one]
  have hN' : W'.valuation (algebraMap K L N) < 1 := by
    rw [hN, map_prod]
    simp only [valuationSubring_valuation_apply_eq W', Finset.prod_const]
    exact pow_lt_one₀ zero_le ha (Finset.card_ne_zero.2 Finset.univ_nonempty)
  rw [← valuation_comap_lt_one_iff, h, valuation_comap_lt_one_iff, hNv] at hN'
  exact lt_irrefl _ hN'

/-- **Krasner's lemma over a henselian field.** Let `L/K` be a finite Galois extension and let `v` be a valuation of `L` such that the valuation ring of `v` on `K` is henselian. If `v (x - y) < v (x - x')` for each conjugate `x' ≠ x` of `x` over `K`, then `x ∈ K(y)`. -/
theorem krasner_of_henselian (v : Valuation L Γ₀)
    [HenselianLocalRing (v.valuationSubring.comap (algebraMap K L))] {x y : L}
    (h : ∀ x' : L, IsConjRoot K x x' → x ≠ x' → v (x - y) < v (x - x')) : x ∈ K⟮y⟯ :=
  krasner_of_valuation_invariant v (valuation_apply_eq_of_henselian v)
    (Algebra.IsSeparable.isSeparable K x) h

/-- **The dense form of Krasner's lemma over a henselian field.** Let `L/K` be a finite Galois extension and let `v` be a valuation of `L` such that the valuation ring of `v` on `K` is henselian. If for each `y ≠ 0` in `L` there is `c ∈ K` with `v (x - c) < v y`, then `x ∈ K`. -/
theorem mem_range_of_henselian (v : Valuation L Γ₀)
    [HenselianLocalRing (v.valuationSubring.comap (algebraMap K L))] {x : L}
    (hdense : ∀ y : L, y ≠ 0 → ∃ c : K, v (x - algebraMap K L c) < v y) :
    x ∈ Set.range (algebraMap K L) :=
  mem_range_of_valuation_invariant v (valuation_apply_eq_of_henselian v)
    (Algebra.IsSeparable.isSeparable K x) hdense

end Galois

section Conjugates

variable {E Ω Γ₀ : Type*} [Field E] [Field Ω] [Algebra E Ω] [LinearOrderedCommGroupWithZero Γ₀]

/-- **Conjugates over a henselian field have the same values.** Let `w` be a valuation of `Ω` and let `E` be a subfield whose valuation ring `w ∩ E` is henselian. Let `x ∈ Ω` be separable over `E`, with its minimal polynomial split in `Ω`, and let `x'` be a conjugate of `x` over `E`. Then `w (p(x')) = w (p(x))` for each `p ∈ E[X]`. -/
theorem valuation_aeval_eq_of_isConjRoot (w : Valuation Ω Γ₀)
    [HenselianLocalRing (w.valuationSubring.comap (algebraMap E Ω))] {x x' : Ω}
    (hx : IsSeparable E x) (hsp : ((minpoly E x).map (algebraMap E Ω)).Splits)
    (h : IsConjRoot E x x') (p : E[X]) : w (aeval x' p) = w (aeval x p) := by
  classical
  set q := minpoly E x
  set M := adjoin E (q.rootSet Ω) with hM
  have : q.IsSplittingField E M := adjoin_rootSet_isSplittingField hsp
  have : FiniteDimensional E M := IsSplittingField.finiteDimensional M q
  have : IsGalois E M := IsGalois.of_separable_splitting_field (p := q) hx
  have hq0 : q ≠ 0 := minpoly.ne_zero hx.isIntegral
  have hxM : x ∈ M := subset_adjoin E _ ((mem_rootSet_of_ne hq0).2 (minpoly.aeval E x))
  have hx'M : x' ∈ M := subset_adjoin E _ ((mem_rootSet_of_ne hq0).2 h.aeval_eq_zero)
  set xM : M := ⟨x, hxM⟩
  set x'M : M := ⟨x', hx'M⟩
  have hconj : IsConjRoot E xM x'M :=
    (isConjRoot_algHom_iff_of_injective (f := M.val) M.val.injective).1 h
  obtain ⟨σ, hσ⟩ := hconj.exists_algEquiv
  -- The valuation of `M` induced by `w`.
  set vM : Valuation M Γ₀ := w.comap (algebraMap M Ω)
  have : HenselianLocalRing (vM.valuationSubring.comap (algebraMap E M)) := by
    have e : vM.valuationSubring.comap (algebraMap E M) =
        w.valuationSubring.comap (algebraMap E Ω) := by
      ext c
      simp only [ValuationSubring.mem_comap, Valuation.mem_valuationSubring_iff, vM,
        Valuation.comap_apply, ← IsScalarTower.algebraMap_apply]
    rw [e]
    infer_instance
  have key := valuation_apply_eq_of_henselian vM σ (aeval x'M p)
  rw [← aeval_algHom_apply, hσ] at key
  simp only [vM, Valuation.comap_apply, ← aeval_algebraMap_apply] at key
  exact key.symm

end Conjugates

end Singularity
