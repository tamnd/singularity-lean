/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3CompletionDegree
import Mathlib.RingTheory.MvPowerSeries.Evaluation
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.MvPowerSeries.Order
import Mathlib.RingTheory.MvPowerSeries.Trunc
import Mathlib.Topology.Algebra.Valued.NormedValued

/-!
# The embedding of the power series ring

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box H4 of the plan for (UP_m) when the value group is not finitely generated. It proves Lemma 6.12.3, part 1, of Volume 9 of the handbook: a positive family `ζ` of a complete valued field `K` over `k` gives one homomorphism `ε : k[[Y]] → K` of `k`-algebras with `ε(Y_i) = ζ_i` and `ν(ε(f)) ≥ n μ` for `f ∈ 𝔪^n`.

## The setting

The field `K` is a complete valued field with values in `ℝ≥0`, as in `Singularity/Valuation/T3CompletionDegree.lean`, and the valuation is not trivial. The valuation is at most `1` on `k`. The family `ζ` is indexed by a finite type `σ`, and each `ζ_i` has the value `v (ζ_i) < 1`. In additive notation this says `ν(ζ_i) > 0`, that is, the family is positive. The number `q = max_i v (ζ_i)` is `exp(-μ)` for `μ = min_i ν(ζ_i)`, and the condition `ν(ε(f)) ≥ n μ` is `v (ε f) ≤ q ^ n`.

## Main definitions

* `embedding hk ζ hζ`: the homomorphism `ε : k[[Y]] → K` of `k`-algebras with `ε(Y_i) = ζ_i`.
* `powerSeriesRing hk ζ hζ`: its image `k[[ζ]]`, a `k`-subalgebra of `K`.

## Main results

* `le_order_of_mem_pow`, `mem_pow_of_le_order`, `mem_maximalIdeal_pow_iff`: for a finite set of variables over a field, `f ∈ 𝔪^n` if and only if each coefficient of `f` of degree less than `n` is `0`.
* `embedding_X`, `embedding_coe`, `hasSum_embedding`: `ε(Y_i) = ζ_i`, `ε` is the evaluation at `ζ` on polynomials, and `ε(f) = Σ_α a_α ζ^α` for `f = Σ_α a_α Y^α`.
* `valuation_embedding_le`: `v (ε f) ≤ q ^ n` for each `f ∈ 𝔪^n`.
* `eq_embedding`, `existsUnique_embedding`: Lemma 6.12.3, part 1. The map `ε` is the only homomorphism of `k`-algebras with these two properties.
* `comp_embedding`, `map_powerSeriesRing`: an isomorphism `ψ` of valued fields over `k` takes `ε` for `ζ` to `ε` for `ψ ∘ ζ`, so `ψ(k[[ζ]]) = k[[ψ ∘ ζ]]`.

## The proof

The valuation ring `𝒪` of `K` is complete, and its topology is linear: the sets `{x : v x ≤ r}` with `r > 0` are ideals of `𝒪` and form a basis of the neighbourhoods of `0`. Each `ζ_i` lies in `𝒪`, and its powers tend to `0`, because `v (ζ_i) < 1`. So the evaluation of Mathlib (`MvPowerSeries.eval₂Hom`) gives a homomorphism `k[[Y]] → 𝒪` for the discrete topology on `k`, with the sum `Σ_α a_α ζ^α`.

For the bound, a series in `𝒪^n` has no coefficient of degree less than `n`, so each term of the sum has a value at most `q ^ n`. The set `{x : v x ≤ q ^ n}` is closed and closed under addition, so it contains the sum. For the uniqueness, let `ε'` be a second map. It agrees with `ε` on polynomials. For each `N` the series `f` minus its truncation `f_N` has no coefficient of degree at most `N`, so it lies in `𝔪^(N+1)`. So `v (ε' f - ε f) ≤ q ^ (N + 1)` for each `N`, and `ε' f = ε f`, because `q < 1`. Here the converse claim, that a series with no coefficient of degree less than `n` lies in `𝔪^n`, is `mem_pow_of_le_order`: such a series is `Σ_i Y_i g_i` with `g_i` of order at least `n - 1`, where `g_i` collects the monomials whose first variable is `Y_i`.

## The scope

* The handbook gives `ε(f)` as the limit of the truncations `f_≤n(ζ)` by the total degree. This file gives `ε(f)` as the sum of the family `a_α ζ^α` (`hasSum_embedding`). The two forms give the same limit.
* Part 2 of Lemma 6.12.3 (the map `ε` is injective) and Proposition 6.12.4 are not in this file. Part 2 uses the structure theorem of Cohen [Mat, Theorem 29.4] and the dimension of `k[[Y]]`. Proposition 6.12.4 uses part 2 and [Mat, Theorem 8.4].
* The results use no quoted literature and no named hypothesis. `#print axioms` of the main results shows only `propext`, `Classical.choice` and `Quot.sound`.

## References

* The handbook, Volume 9, Section 6.12: Lemma 6.12.3, part 1, and the definition of `k[[T, X]]` after it.
* The research notes on Target T3: the blueprint L2, boxes C4 and C9.
-/

namespace Singularity

namespace T3PowerSeriesEmbedding

open scoped NNReal Topology
open MvPowerSeries Filter

/-! ### The powers of the maximal ideal and the order -/

section Order

variable {σ R : Type*} [CommRing R]

/-- **A series in `I ^ n` has order at least `n`.** Let `I` be an ideal of `R[[Y]]` whose elements have constant coefficient `0`. Then each element of `I ^ n` has no coefficient of degree less than `n`. -/
theorem le_order_of_mem_pow {I : Ideal (MvPowerSeries σ R)}
    (hI : ∀ g ∈ I, constantCoeff g = 0) :
    ∀ (n : ℕ) {f : MvPowerSeries σ R}, f ∈ I ^ n → (n : ℕ∞) ≤ f.order
  | 0, _, _ => by simp
  | n + 1, f, hf => by
    rw [pow_succ'] at hf
    refine Submodule.mul_induction_on hf ?_ ?_
    · intro a ha b hb
      calc ((n + 1 : ℕ) : ℕ∞) = 1 + (n : ℕ∞) := by push_cast; exact add_comm _ _
        _ ≤ a.order + b.order :=
          add_le_add (one_le_order_iff_constCoeff_eq_zero.mpr (hI a ha))
            (le_order_of_mem_pow hI n hb)
        _ ≤ (a * b).order := le_order_mul
    · intro x y hx hy
      exact (le_min hx hy).trans min_order_le_add

/-- **A series of order at least `n` lies in `(Y) ^ n`.** For a finite set of variables, a series with no coefficient of degree less than `n` lies in the `n`-th power of the ideal generated by the variables. -/
theorem mem_pow_of_le_order [Fintype σ] :
    ∀ (n : ℕ) {f : MvPowerSeries σ R}, (n : ℕ∞) ≤ f.order →
      f ∈ Ideal.span (Set.range (X : σ → MvPowerSeries σ R)) ^ n
  | 0, _, _ => by simp
  | n + 1, f, hf => by
    classical
    let _ : LinearOrder σ := LinearOrder.lift' _ (Fintype.equivFin σ).injective
    let g : σ → MvPowerSeries σ R := fun i e =>
      if ∀ j < i, e j = 0 then coeff (e + Finsupp.single i 1) f else 0
    have hg : ∀ i, (n : ℕ∞) ≤ (g i).order := by
      intro i
      refine nat_le_order fun d hd => ?_
      rw [coeff_apply]
      change (if ∀ j < i, d j = 0 then coeff (d + Finsupp.single i 1) f else 0) = 0
      split_ifs
      · apply coeff_of_lt_order
        refine lt_of_lt_of_le ?_ hf
        rw [map_add, Finsupp.degree_single]
        exact_mod_cast Nat.add_lt_add_right hd 1
      · rfl
    have hX : ∀ i d, coeff d (X i * g i) =
        if d i ≠ 0 ∧ ∀ j < i, d j = 0 then coeff d f else 0 := by
      intro i d
      rw [X_def, coeff_monomial_mul, one_mul]
      by_cases hd : Finsupp.single i 1 ≤ d
      · have hi : d i ≠ 0 := Nat.one_le_iff_ne_zero.mp (Finsupp.single_le_iff.mp hd)
        have hsub : ∀ j < i, (d - Finsupp.single i 1 : σ →₀ ℕ) j = d j := fun j hj => by
          rw [Finsupp.tsub_apply, Finsupp.single_apply, ite_eq_right hj.ne', tsub_zero]
        rw [ite_eq_left hd, coeff_apply]
        change (if ∀ j < i, (d - Finsupp.single i 1 : σ →₀ ℕ) j = 0 then
          coeff (d - Finsupp.single i 1 + Finsupp.single i 1) f else 0) = _
        rw [tsub_add_cancel_of_le hd]
        by_cases hc : ∀ j < i, d j = 0
        · rw [ite_eq_left fun j hj => (hsub j hj).trans (hc j hj), ite_eq_left ⟨hi, hc⟩]
        · rw [ite_eq_right fun h => hc fun j hj => (hsub j hj).symm.trans (h j hj),
            ite_eq_right fun h => hc h.2]
      · rw [ite_eq_right hd, ite_eq_right]
        rintro ⟨h1, -⟩
        exact hd (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr h1))
    have hsum : f = ∑ i, X i * g i := by
      ext d
      rw [map_sum]
      simp_rw [hX]
      by_cases hd0 : d = 0
      · subst hd0
        rw [coeff_of_lt_order (lt_of_lt_of_le (by simp) hf)]
        simp
      · have hne : d.support.Nonempty := Finsupp.support_nonempty_iff.mpr hd0
        have hP0 : d (d.support.min' hne) ≠ 0 ∧ ∀ j < d.support.min' hne, d j = 0 := by
          refine ⟨Finsupp.mem_support_iff.mp (d.support.min'_mem hne), fun j hj => ?_⟩
          by_contra h
          exact absurd (d.support.min'_le j (Finsupp.mem_support_iff.mpr h)) (not_le.mpr hj)
        rw [Finset.sum_eq_single (d.support.min' hne), ite_eq_left hP0]
        · intro i _ hi
          rw [ite_eq_right]
          rintro ⟨h1, h2⟩
          have hle : d.support.min' hne ≤ i := d.support.min'_le i (Finsupp.mem_support_iff.mpr h1)
          exact hP0.1 (h2 _ (lt_of_le_of_ne hle (Ne.symm hi)))
        · intro h
          exact absurd (Finset.mem_univ _) h
    rw [hsum, pow_succ']
    exact Ideal.sum_mem _ fun i _ =>
      Ideal.mul_mem_mul (Ideal.subset_span ⟨i, rfl⟩) (mem_pow_of_le_order n (hg i))

/-- **The powers of the maximal ideal of `k[[Y]]`.** For a finite set of variables over a field `k`, a series lies in `𝔪^n` if and only if each of its coefficients of degree less than `n` is `0`. -/
theorem mem_maximalIdeal_pow_iff {k : Type*} [Field k] [Fintype σ] {n : ℕ}
    {f : MvPowerSeries σ k} :
    f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ k) ^ n ↔ (n : ℕ∞) ≤ f.order := by
  constructor
  · refine le_order_of_mem_pow (fun g hg => ?_) n
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_constantCoeff] at hg
    by_contra h
    exact hg (isUnit_iff_ne_zero.mpr h)
  · intro hf
    refine Ideal.pow_right_mono ?_ n (mem_pow_of_le_order n hf)
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      isUnit_iff_constantCoeff, constantCoeff_X]
    exact not_isUnit_zero

end Order

/-! ### The topology of the valuation ring -/

section Topology

variable {K : Type*} [Field K] [Valued K ℝ≥0] [(Valued.v : Valuation K ℝ≥0).IsNontrivial]

/-- **The closed balls are closed.** -/
theorem isClosed_setOf_le (r : ℝ≥0) : IsClosed {x : K | Valued.v x ≤ r} := by
  let := T3CompletionDegree.rankOne (Valued.v : Valuation K ℝ≥0)
  let := Valued.toNormedField K ℝ≥0
  have h : {x : K | Valued.v x ≤ r} = Metric.closedBall 0 r := by
    ext x
    rw [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right,
      T3CompletionDegree.norm_eq, NNReal.coe_le_coe]
  rw [h]
  exact Metric.isClosed_closedBall

/-- **The closed balls form a basis at `0`.** -/
theorem hasBasis_nhds_zero :
    (𝓝 (0 : K)).HasBasis (fun r : ℝ≥0 => 0 < r) fun r => {x : K | Valued.v x ≤ r} := by
  let := T3CompletionDegree.rankOne (Valued.v : Valuation K ℝ≥0)
  let := Valued.toNormedField K ℝ≥0
  have h : ∀ r : ℝ≥0, {x : K | Valued.v x ≤ r} = Metric.closedBall 0 r := by
    intro r
    ext x
    rw [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right,
      T3CompletionDegree.norm_eq, NNReal.coe_le_coe]
  refine Metric.nhds_basis_closedBall.to_hasBasis (fun ε hε => ?_) (fun r hr => ?_)
  · refine ⟨⟨ε, hε.le⟩, hε, fun x hx => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, T3CompletionDegree.norm_eq]
    exact NNReal.coe_le_coe.mpr hx
  · exact ⟨r, hr, by rw [h]⟩

/-- **A Hausdorff space.** -/
theorem t2Space : T2Space K := by
  let := T3CompletionDegree.rankOne (Valued.v : Valuation K ℝ≥0)
  let := Valued.toNormedField K ℝ≥0
  infer_instance

/-- **The closed balls of the valuation ring.** The ideal `{x ∈ 𝒪 : v x ≤ r}` of the valuation ring `𝒪`. -/
def ballIdeal (K : Type*) [Field K] [Valued K ℝ≥0] (r : ℝ≥0) : Ideal (Valued.v : Valuation K ℝ≥0).integer where
  carrier := {x | Valued.v (x : K) ≤ r}
  add_mem' {a b} ha hb := by
    rw [Set.mem_ofPred_eq, Subring.coe_add]
    exact Valuation.map_add_le _ ha hb
  zero_mem' := by simp
  smul_mem' c x hx := by
    rw [Set.mem_ofPred_eq, smul_eq_mul, Subring.coe_mul, map_mul]
    exact (mul_le_of_le_one_left (by positivity) c.2).trans hx

/-- **The closed balls of the valuation ring form a basis at `0`.** -/
theorem hasBasis_nhds_zero_integer :
    (𝓝 (0 : (Valued.v : Valuation K ℝ≥0).integer)).HasBasis (fun r : ℝ≥0 => 0 < r)
      fun r => ((ballIdeal K r : Ideal (Valued.v : Valuation K ℝ≥0).integer) :
        Set (Valued.v : Valuation K ℝ≥0).integer) := by
  have h := (hasBasis_nhds_zero (K := K)).comap
    ((↑) : (Valued.v : Valuation K ℝ≥0).integer → K)
  rw [← nhds_subtype_eq_comap] at h
  exact h

omit [(Valued.v : Valuation K ℝ≥0).IsNontrivial] in
/-- **The valuation ring is a uniform group.** -/
theorem isUniformAddGroup_integer :
    IsUniformAddGroup (Valued.v : Valuation K ℝ≥0).integer :=
  IsUniformAddGroup.comap (Valued.v : Valuation K ℝ≥0).integer.subtype

/-- **The valuation ring is Hausdorff.** -/
theorem t2Space_integer : T2Space (Valued.v : Valuation K ℝ≥0).integer :=
  haveI := t2Space (K := K)
  inferInstance

omit [(Valued.v : Valuation K ℝ≥0).IsNontrivial] in
/-- **The valuation ring is complete.** -/
theorem completeSpace_integer [CompleteSpace K] :
    CompleteSpace (Valued.v : Valuation K ℝ≥0).integer :=
  @IsClosed.completeSpace_coe K _ _ _ (Valued.isClosed_integer K)

/-- **The topology of the valuation ring is linear.** -/
theorem isLinearTopology_integer :
    IsLinearTopology (Valued.v : Valuation K ℝ≥0).integer
      (Valued.v : Valuation K ℝ≥0).integer :=
  IsLinearTopology.mk_of_hasBasis _ hasBasis_nhds_zero_integer

end Topology

/-! ### The embedding -/

section Embedding

attribute [local instance] isUniformAddGroup_integer t2Space_integer completeSpace_integer
  isLinearTopology_integer

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [Valued K ℝ≥0]
  [(Valued.v : Valuation K ℝ≥0).IsNontrivial] [CompleteSpace K] {σ : Type*} [Fintype σ]
  (hk : ∀ c : k, Valued.v (algebraMap k K c) ≤ 1) (ζ : σ → K)
  (hζ : ∀ i, Valued.v (ζ i) < 1)

/-- **The map `k → 𝒪`.** -/
noncomputable def algebraMapInteger : k →+* (Valued.v : Valuation K ℝ≥0).integer :=
  (algebraMap k K).codRestrict _ hk

/-- **The family `ζ` in the valuation ring.** -/
def coordInteger : σ → (Valued.v : Valuation K ℝ≥0).integer :=
  fun i => ⟨ζ i, (hζ i).le⟩

omit [CompleteSpace K] in
include hζ in
/-- **The family `ζ` can be evaluated.** Each `ζ_i` has the value `v (ζ_i) < 1`, so its powers tend to `0` in `𝒪`. -/
theorem hasEval_coordInteger : HasEval (coordInteger ζ hζ) := by
  refine ⟨fun i => ?_, ?_⟩
  · refine (hasBasis_nhds_zero_integer.tendsto_right_iff).mpr fun r hr => ?_
    obtain ⟨N, hN⟩ := NNReal.exists_pow_lt_of_lt_one hr (hζ i)
    refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
    change Valued.v (ζ i ^ n) ≤ r
    rw [map_pow]
    exact (pow_le_pow_of_le_one (by positivity) (hζ i).le hn).trans hN.le
  · rw [Filter.cofinite_eq_bot]
    exact tendsto_bot

/-- **The embedding `ε : k[[Y]] → K`.** Volume 9, Lemma 6.12.3 of the handbook. The homomorphism of `k`-algebras with `ε(Y_i) = ζ_i`, given by the evaluation at `ζ` in the valuation ring `𝒪`. -/
noncomputable def embedding : MvPowerSeries σ k →ₐ[k] K :=
  letI : UniformSpace k := ⊥
  { (Valued.v : Valuation K ℝ≥0).integer.subtype.comp
      (eval₂Hom (φ := algebraMapInteger hk) continuous_of_discreteTopology
        (hasEval_coordInteger ζ hζ)) with
    commutes' := fun c => by
      change (((eval₂Hom (φ := algebraMapInteger hk) continuous_of_discreteTopology
        (hasEval_coordInteger ζ hζ)) (algebraMap k (MvPowerSeries σ k) c) :
          (Valued.v : Valuation K ℝ≥0).integer) : K) = algebraMap k K c
      rw [coe_eval₂Hom, ← c_eq_algebraMap, eval₂_C]
      rfl }

theorem embedding_apply (f : MvPowerSeries σ k) :
    letI : UniformSpace k := ⊥
    embedding hk ζ hζ f = ((eval₂ (algebraMapInteger hk) (coordInteger ζ hζ) f :
      (Valued.v : Valuation K ℝ≥0).integer) : K) := by
  let : UniformSpace k := ⊥
  change (((eval₂Hom (φ := algebraMapInteger hk) continuous_of_discreteTopology
    (hasEval_coordInteger ζ hζ)) f : (Valued.v : Valuation K ℝ≥0).integer) : K) = _
  rw [coe_eval₂Hom]

/-- **`ε(Y_i) = ζ_i`.** -/
@[simp]
theorem embedding_X (i : σ) : embedding hk ζ hζ (X i) = ζ i := by
  let : UniformSpace k := ⊥
  rw [embedding_apply, eval₂_X]
  rfl

/-- **On polynomials `ε` is the evaluation at `ζ`.** -/
theorem embedding_coe (p : MvPolynomial σ k) :
    embedding hk ζ hζ (p : MvPowerSeries σ k) = MvPolynomial.aeval ζ p := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [MvPolynomial.coe_C, c_eq_algebraMap, AlgHom.commutes, MvPolynomial.aeval_C]
  | add p q hp hq => rw [MvPolynomial.coe_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [MvPolynomial.coe_mul, MvPolynomial.coe_X, map_mul, map_mul, hp, embedding_X,
      MvPolynomial.aeval_X]

/-- **The sum `ε(f) = Σ_α a_α ζ^α`.** Volume 9, Lemma 6.12.3, part 1, of the handbook, the formula for `ε`, in the form of a sum of a family. -/
theorem hasSum_embedding (f : MvPowerSeries σ k) :
    HasSum (fun d : σ →₀ ℕ => algebraMap k K (coeff d f) * d.prod fun s e => ζ s ^ e)
      (embedding hk ζ hζ f) := by
  let : UniformSpace k := ⊥
  have h := (hasSum_eval₂ (φ := algebraMapInteger hk) continuous_of_discreteTopology
    (hasEval_coordInteger ζ hζ) f).map
      (Valued.v : Valuation K ℝ≥0).integer.subtype.toAddMonoidHom continuous_subtype_val
  rw [embedding_apply]
  convert h using 1
  · funext d
    simp only [Function.comp_apply, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass,
      Subring.coe_subtype, Subring.coe_mul, Finsupp.prod, SubmonoidClass.coe_finsetProd,
      SubmonoidClass.coe_pow]
    rfl
  · rfl

/-- **The bound `q`.** The largest value `q = max_i v (ζ_i)`. In additive notation it is `exp(-μ)` for the least value `μ` of the family. -/
noncomputable def bound : ℝ≥0 :=
  Finset.univ.sup fun i => Valued.v (ζ i)

omit [(Valued.v : Valuation K ℝ≥0).IsNontrivial] [CompleteSpace K] in
theorem le_bound (i : σ) : Valued.v (ζ i) ≤ bound ζ :=
  Finset.le_sup (f := fun i => Valued.v (ζ i)) (Finset.mem_univ i)

omit [(Valued.v : Valuation K ℝ≥0).IsNontrivial] [CompleteSpace K] in
include hζ in
theorem bound_lt_one : bound ζ < 1 :=
  (Finset.sup_lt_iff zero_lt_one).mpr fun i _ => hζ i

omit [(Valued.v : Valuation K ℝ≥0).IsNontrivial] [CompleteSpace K] in
/-- **A monomial of degree `n` has a value at most `q ^ n`.** -/
theorem valuation_prod_le (d : σ →₀ ℕ) :
    Valued.v (d.prod fun s e => ζ s ^ e) ≤ bound ζ ^ Finsupp.degree d := by
  rw [Finsupp.prod, map_prod, Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod fun i _ => ?_
  rw [map_pow]
  exact pow_le_pow_left₀ (by positivity) (le_bound ζ i) _

include hk hζ in
/-- **The bound of a series of order at least `n`.** If each coefficient of `f` of degree less than `n` is `0`, then `v (ε f) ≤ q ^ n`. -/
theorem valuation_embedding_le_of_le_order {n : ℕ} {f : MvPowerSeries σ k}
    (hf : (n : ℕ∞) ≤ f.order) : Valued.v (embedding hk ζ hζ f) ≤ bound ζ ^ n := by
  have hterm : ∀ d : σ →₀ ℕ,
      Valued.v (algebraMap k K (coeff d f) * d.prod fun s e => ζ s ^ e) ≤ bound ζ ^ n := by
    intro d
    by_cases hd : ((Finsupp.degree d : ℕ) : ℕ∞) < f.order
    · rw [coeff_of_lt_order hd, map_zero, zero_mul, map_zero]
      positivity
    · have hn : n ≤ Finsupp.degree d := by
        exact_mod_cast hf.trans (not_lt.mp hd)
      rw [map_mul]
      calc Valued.v (algebraMap k K (coeff d f)) * Valued.v (d.prod fun s e => ζ s ^ e)
          ≤ 1 * bound ζ ^ Finsupp.degree d :=
            mul_le_mul' (hk _) (valuation_prod_le ζ d)
        _ ≤ bound ζ ^ n := by
            rw [one_mul]
            exact pow_le_pow_of_le_one (by positivity) (bound_lt_one ζ hζ).le hn
  refine (isClosed_setOf_le (bound ζ ^ n)).mem_of_tendsto (hasSum_embedding hk ζ hζ f)
    (Eventually.of_forall fun s => ?_)
  exact Valuation.map_sum_le _ fun d _ => hterm d

include hk hζ in
/-- **The bound `ν(ε(f)) ≥ n μ`.** Volume 9, Lemma 6.12.3, part 1, of the handbook, the bound. For `f ∈ 𝔪^n` we have `v (ε f) ≤ q ^ n`. -/
theorem valuation_embedding_le {n : ℕ} {f : MvPowerSeries σ k}
    (hf : f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ k) ^ n) :
    Valued.v (embedding hk ζ hζ f) ≤ bound ζ ^ n :=
  valuation_embedding_le_of_le_order hk ζ hζ (mem_maximalIdeal_pow_iff.mp hf)

include hk hζ in
/-- **The uniqueness of `ε`.** Volume 9, Lemma 6.12.3, part 1, of the handbook, the uniqueness. Let `ε'` be a homomorphism of `k`-algebras with `ε'(Y_i) = ζ_i` and `v (ε' f) ≤ q ^ n` for each `f ∈ 𝔪^n`. Then `ε' = ε`. -/
theorem eq_embedding (ε' : MvPowerSeries σ k →ₐ[k] K) (hX : ∀ i, ε' (X i) = ζ i)
    (hle : ∀ (n : ℕ) (f : MvPowerSeries σ k),
      f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ k) ^ n →
        Valued.v (ε' f) ≤ bound ζ ^ n) :
    ε' = embedding hk ζ hζ := by
  classical
  have hpoly : ∀ p : MvPolynomial σ k, ε' (p : MvPowerSeries σ k) = MvPolynomial.aeval ζ p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c => rw [MvPolynomial.coe_C, c_eq_algebraMap, AlgHom.commutes, MvPolynomial.aeval_C]
    | add p q hp hq => rw [MvPolynomial.coe_add, map_add, map_add, hp, hq]
    | mul_X p i hp =>
      rw [MvPolynomial.coe_mul, MvPolynomial.coe_X, map_mul, map_mul, hp, hX,
        MvPolynomial.aeval_X]
  ext f
  by_contra hne
  have hpos : 0 < Valued.v (ε' f - embedding hk ζ hζ f) :=
    pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr (sub_ne_zero.mpr hne))
  obtain ⟨N, hN⟩ := NNReal.exists_pow_lt_of_lt_one hpos (bound_lt_one ζ hζ)
  let c : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => N
  let p : MvPolynomial σ k := trunc' k c f
  have hord : (N : ℕ∞) ≤ (f - (p : MvPowerSeries σ k)).order := by
    refine nat_le_order fun d hd => ?_
    have hdc : d ≤ c := fun i => by
      change d i ≤ N
      exact ((Finsupp.le_degree i d).trans_lt hd).le
    rw [map_sub, MvPolynomial.coeff_coe, coeff_trunc', ite_eq_left hdc, sub_self]
  have hmem : f - (p : MvPowerSeries σ k) ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ k) ^ N :=
    mem_maximalIdeal_pow_iff.mpr hord
  have h1 := hle N _ hmem
  have h2 := valuation_embedding_le hk ζ hζ hmem
  rw [map_sub, hpoly] at h1
  rw [map_sub, embedding_coe] at h2
  have h3 : ε' f - embedding hk ζ hζ f =
      (ε' f - MvPolynomial.aeval ζ p) - (embedding hk ζ hζ f - MvPolynomial.aeval ζ p) := by
    ring
  have h4 := Valuation.map_sub (Valued.v : Valuation K ℝ≥0) (ε' f - MvPolynomial.aeval ζ p)
    (embedding hk ζ hζ f - MvPolynomial.aeval ζ p)
  rw [← h3] at h4
  exact absurd (h4.trans (max_le h1 h2)) (not_le.mpr hN)

include hk hζ in
/-- **Lemma 6.12.3, part 1.** Volume 9, Lemma 6.12.3, part 1, of the handbook. Let `ζ` be a positive family of a complete valued field `K` over `k`. There is exactly one homomorphism of `k`-algebras `ε : k[[Y]] → K` with `ε(Y_i) = ζ_i` for each `i` and `v (ε f) ≤ q ^ n` for each `n` and each `f ∈ 𝔪^n`. -/
theorem existsUnique_embedding :
    ∃! ε : MvPowerSeries σ k →ₐ[k] K, (∀ i, ε (X i) = ζ i) ∧
      ∀ (n : ℕ) (f : MvPowerSeries σ k),
        f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ k) ^ n → Valued.v (ε f) ≤ bound ζ ^ n :=
  ⟨embedding hk ζ hζ, ⟨embedding_X hk ζ hζ, fun _ _ hf => valuation_embedding_le hk ζ hζ hf⟩,
    fun ε' h => eq_embedding hk ζ hζ ε' h.1 h.2⟩

/-- **The ring `k[[ζ]]`.** The image of the embedding `ε`, a `k`-subalgebra of `K`. -/
noncomputable def powerSeriesRing : Subalgebra k K :=
  (embedding hk ζ hζ).range

/-- **The elements of `k[[ζ]]` have values at most `1`.** -/
theorem valuation_le_one_of_mem {x : K} (hx : x ∈ powerSeriesRing hk ζ hζ) :
    Valued.v x ≤ 1 := by
  obtain ⟨f, rfl⟩ := hx
  simpa using valuation_embedding_le_of_le_order hk ζ hζ (n := 0) (f := f) (by simp)

include hk hζ in
/-- **An isomorphism of valued fields moves `ε`.** Let `ψ` be an isomorphism of `k`-algebras of `K` onto `L` that keeps the values. Then `ψ ∘ ε` is the embedding for the family `ψ ∘ ζ`. -/
theorem comp_embedding {L : Type*} [Field L] [Algebra k L] [Valued L ℝ≥0]
    [(Valued.v : Valuation L ℝ≥0).IsNontrivial] [CompleteSpace L] (ψ : K ≃ₐ[k] L)
    (hψ : ∀ x, Valued.v (ψ x) = Valued.v x) (hk' : ∀ c : k, Valued.v (algebraMap k L c) ≤ 1)
    (hζ' : ∀ i, Valued.v (ψ (ζ i)) < 1) :
    (ψ : K →ₐ[k] L).comp (embedding hk ζ hζ) = embedding hk' (fun i => ψ (ζ i)) hζ' := by
  have hb : bound (fun i => ψ (ζ i)) = bound ζ := by
    simp only [bound, hψ]
  refine eq_embedding hk' _ hζ' _ (fun i => ?_) (fun n f hf => ?_)
  · simp
  · rw [hb]
    simpa [hψ] using valuation_embedding_le hk ζ hζ hf

include hk hζ in
/-- **`ψ(k[[ζ]]) = k[[ψ ∘ ζ]]`.** An isomorphism of valued fields over `k` maps the ring `k[[ζ]]` onto the ring `k[[ψ ∘ ζ]]`. -/
theorem map_powerSeriesRing {L : Type*} [Field L] [Algebra k L] [Valued L ℝ≥0]
    [(Valued.v : Valuation L ℝ≥0).IsNontrivial] [CompleteSpace L] (ψ : K ≃ₐ[k] L)
    (hψ : ∀ x, Valued.v (ψ x) = Valued.v x) (hk' : ∀ c : k, Valued.v (algebraMap k L c) ≤ 1)
    (hζ' : ∀ i, Valued.v (ψ (ζ i)) < 1) :
    (powerSeriesRing hk ζ hζ).map (ψ : K →ₐ[k] L) =
      powerSeriesRing hk' (fun i => ψ (ζ i)) hζ' := by
  rw [powerSeriesRing, powerSeriesRing, ← comp_embedding hk ζ hζ ψ hψ hk' hζ', AlgHom.range_comp]

end Embedding

end T3PowerSeriesEmbedding

end Singularity
