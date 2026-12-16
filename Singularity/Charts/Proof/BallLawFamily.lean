/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.BallLawCoeff

/-!
# The family of the push of a push

The push of a push along a ball `q` (item PC.9 of #1432) is computed with one family of Hahn series on triples `(g, x, y)` of multi-indices: the term `π(h^|g| coeff_g q(f)) / π(h)^|g| · n_{g,x,y} X^x X′^y`, where `n_{g,x,y}` is the coefficient of `X^x X′^y` in the `g`-th power of the law (`Charts.lawPolyPow`). It vanishes unless `|g| ≤ |x| + |y|`, so it is small when `|π| ≤ 1` on `R` and `|X_i| ≤ m`, `|X′_i| ≤ m′` with `m, m′ < |π h|` (`Charts.isSmall_recentreTerm`). Its sums along `g` are the terms of the push at the law `X ⊕ X′` (`Charts.fiberSum_fst_recentreTerm`), since the law is a polynomial.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal MvPowerSeries

universe u

namespace Singularity.Charts

section Small

variable {κ : Type*} [Field κ] {σ τ : Type*} [Finite σ] [Finite τ]

/-- A family on pairs `(g, E)` of multi-indices bounded by `C q^|E|`, with `q < 1`, that vanishes unless `|g| ≤ |E|`, is small. -/
theorem isSmall_of_le_mul_pow_of_degree_le {a : (σ →₀ ℕ) × (τ →₀ ℕ) → HahnSeries ℝ κ}
    {C q : ℝ≥0} (hq : q < 1) (h : ∀ p, absVal (a p) ≤ C * q ^ p.2.degree)
    (h0 : ∀ p, p.2.degree < p.1.degree → a p = 0) : IsSmall a := by
  intro ε hε
  rcases eq_or_ne C 0 with rfl | hC
  · refine Set.finite_empty.subset fun p hp => ?_
    exact absurd ((hp.trans (h p)).trans_eq (zero_mul _)) (not_le.2 hε)
  obtain ⟨N, hN⟩ := NNReal.exists_pow_lt_of_lt_one (div_pos hε (pos_iff_ne_zero.2 hC)) hq
  refine ((Finsupp.finite_of_degree_le (σ := σ) N).prod
    (Finsupp.finite_of_degree_le (σ := τ) N)).subset fun p hp => ?_
  have hp : ε ≤ absVal (a p) := hp
  have hE : p.2.degree ≤ N := by
    by_contra hNe
    have : C * q ^ p.2.degree < ε :=
      calc C * q ^ p.2.degree ≤ C * q ^ N :=
            mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one zero_le hq.le (not_le.1 hNe).le) zero_le
        _ < C * (ε / C) := mul_lt_mul_of_pos_left hN (pos_iff_ne_zero.2 hC)
        _ = ε := mul_div_cancel₀ ε hC
    exact absurd (hp.trans (h p)) (not_le.2 this)
  have hg : p.1.degree ≤ N := by
    by_contra hNg
    rw [h0 p (lt_of_le_of_lt hE (not_le.1 hNg)), map_zero] at hp
    exact absurd hp (not_le.2 hε)
  exact ⟨hg, hE⟩

end Small

section Eval

variable {d : ℕ} {A : Type*} [CommRing A]

/-- A product over the multi-indices on `Fin d ⊕ Fin d` splits into the products over its two halves. -/
theorem prod_sumElim_pow (x y : Fin d →₀ ℕ) (X X' : Fin d → A) :
    ((Finsupp.sumFinsuppEquivProdFinsupp.symm (x, y)).prod fun i j => Sum.elim X X' i ^ j) =
      (x.prod fun i j => X i ^ j) * y.prod fun i j => X' i ^ j := by
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Finsupp.sumFinsuppEquivProdFinsupp_symm_inl,
    Finsupp.sumFinsuppEquivProdFinsupp_symm_inr]

/-- The `g`-th power of the law at `(X, X′)` is the finite sum of its monomials. -/
theorem sum_lawPolyPow_coeff (ε : Fin d → Bool) (g : Fin d →₀ ℕ) (X X' : Fin d → A) :
    ∑ E ∈ (lawPolyPow ε g).support, ((lawPolyPow ε g).coeff E : A) *
        (E.prod fun i j => Sum.elim X X' i ^ j) =
      g.prod fun i j => ballLaw ε X X' i ^ j := by
  have h1 : MvPolynomial.eval₂Hom (Int.castRingHom A) (Sum.elim X X') (lawPolyPow ε g) =
      g.prod fun i j => ballLaw ε X X' i ^ j := by
    rw [lawPolyPow, map_finsuppProd]
    refine Finsupp.prod_congr fun i _ => ?_
    rw [map_pow]
    congr 1
    simp only [lawPoly, ballLaw]
    split_ifs <;> simp
  rw [← h1, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq]
  exact Finset.sum_congr rfl fun E _ => by rw [eq_intCast]; rfl

end Eval

theorem prod_div_pow_eq {F : Type*} [Field F] {ι : Type*} (e : ι →₀ ℕ) (Y : ι → F) (c : F) :
    (e.prod fun i n => (Y i / c) ^ n) = (e.prod fun i n => Y i ^ n) / c ^ e.degree := by
  simp only [Finsupp.prod, div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum,
    Finsupp.degree_apply]

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {L : IntermediateField k (HahnSeries ℝ κ)} {d : ℕ}
  {ξ : Fin d → L} {q : L →ₐ[k] MvPowerSeries (Fin d) L}
  {R : Subalgebra k (HahnSeries ℝ κ)} {hRL : R ≤ L.toSubalgebra} {h : R}

variable (hh : IsBallDenominator R hRL q h) (π : R →ₐ[k] HahnSeries ℝ κ) (ε : Fin d → Bool)
  (X X' : Fin d → HahnSeries ℝ κ)

/-- The terms `π(h^|g| coeff_g q(f)) / π(h)^|g| · n_{g,E} (X, X′)^E` of the push of a push, where `n_{g,E}` is the coefficient of `(X, X′)^E` in the `g`-th power of the law. -/
noncomputable def recentreTerm (f : R) (p : (Fin d →₀ ℕ) × (Fin d ⊕ Fin d →₀ ℕ)) :
    HahnSeries ℝ κ :=
  π ⟨_, hh f p.1⟩ / π h ^ p.1.degree * ((lawPolyPow ε p.1).coeff p.2 : HahnSeries ℝ κ) *
    p.2.prod fun i j => Sum.elim X X' i ^ j

variable {hh π ε X X'}

theorem recentreTerm_eq_zero (f : R) {p : (Fin d →₀ ℕ) × (Fin d ⊕ Fin d →₀ ℕ)}
    (hp : p.2.degree < p.1.degree) : recentreTerm hh π ε X X' f p = 0 := by
  rw [recentreTerm, vanishesBelow_lawPolyPow ε p.1 p.2 hp, Int.cast_zero, mul_zero, zero_mul]

theorem absVal_recentreTerm_le (hπ : ∀ f, absVal (π f) ≤ 1) {m : ℝ≥0}
    (hm : m < absVal (π h)) (hX : ∀ i, absVal (X i) ≤ m) (hX' : ∀ i, absVal (X' i) ≤ m)
    (f : R) (p : (Fin d →₀ ℕ) × (Fin d ⊕ Fin d →₀ ℕ)) :
    absVal (recentreTerm hh π ε X X' f p) ≤ 1 * (m / absVal (π h)) ^ p.2.degree := by
  rcases lt_or_ge p.2.degree p.1.degree with hp | hp
  · rw [recentreTerm_eq_zero f hp, map_zero]
    exact zero_le
  have hπh : 0 < absVal (π h) := zero_le.trans_lt hm
  have hπ1 : absVal (π h) ≤ 1 := hπ h
  have hn : absVal (((lawPolyPow ε p.1).coeff p.2 : ℤ) : HahnSeries ℝ κ) ≤ 1 :=
    intCast_mem (absVal (κ := κ)).integer _
  have hE : absVal (p.2.prod fun i j => Sum.elim X X' i ^ j) ≤ m ^ p.2.degree := by
    rw [Finsupp.prod, map_prod, Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod fun i _ => ?_
    rw [map_pow]
    refine pow_le_pow_left' ?_ _
    rcases i with i | i
    · exact hX i
    · exact hX' i
  rw [recentreTerm, map_mul, map_mul, map_div₀, map_pow, one_mul, div_pow]
  calc absVal (π ⟨_, hh f p.1⟩) / absVal (π h) ^ p.1.degree *
        absVal (((lawPolyPow ε p.1).coeff p.2 : ℤ) : HahnSeries ℝ κ) *
        absVal (p.2.prod fun i j => Sum.elim X X' i ^ j)
      ≤ 1 / absVal (π h) ^ p.2.degree * 1 * m ^ p.2.degree := by
        refine mul_le_mul' (mul_le_mul' ?_ hn) hE
        exact div_le_div₀ zero_le (hπ _) (pow_pos hπh _) (pow_le_pow_of_le_one zero_le hπ1 hp)
    _ = m ^ p.2.degree / absVal (π h) ^ p.2.degree := by ring

theorem isSmall_recentreTerm (hπ : ∀ f, absVal (π f) ≤ 1) {m : ℝ≥0}
    (hm : m < absVal (π h)) (hX : ∀ i, absVal (X i) ≤ m) (hX' : ∀ i, absVal (X' i) ≤ m)
    (f : R) : IsSmall (recentreTerm hh π ε X X' f) :=
  isSmall_of_le_mul_pow_of_degree_le ((div_lt_one (zero_le.trans_lt hm)).2 hm)
    (absVal_recentreTerm_le hπ hm hX hX' f) fun _ hp => recentreTerm_eq_zero f hp

/-- Summing the terms along `g` gives the terms of the push at the law `X ⊕ X′`. -/
theorem fiberSum_fst_recentreTerm {f : R} (h0 : IsSmall (recentreTerm hh π ε X X' f)) (g : Fin d →₀ ℕ) :
    h0.fiberSum Prod.fst g = ballPushTerm hh π (ballLaw ε X X') f g := by
  classical
  rw [IsSmall.fiberSum, IsSmall.hsum_eq_sum _ (s := {g} ×ˢ (lawPolyPow ε g).support)]
  · rw [Finset.sum_product, Finset.sum_singleton, ballPushTerm, prod_div_pow_eq,
      ← sum_lawPolyPow_coeff, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun E _ => ?_
    rw [ite_eq_left rfl, recentreTerm]
    ring
  · rintro ⟨g', E⟩ hi
    dsimp only
    split_ifs with hg
    · subst hg
      simp only [Finset.mem_product, Finset.mem_singleton, true_and, MvPolynomial.mem_support_iff,
        not_not] at hi
      rw [recentreTerm, hi, Int.cast_zero, mul_zero, zero_mul]
    · rfl

/-- Summing the terms along `g` at `E = (x, y)` gives the term of the push at `X` of the `y`-th coefficient of `q(f)`, times `X′^y`. -/
theorem fiberSum_snd_recentreTerm (hq : IsCoordinateBall ξ ε q)
    [Algebra.IsSeparable (IntermediateField.adjoin k (Set.range ξ)) L] (hπh : π h ≠ 0) {f : R}
    (h0 : IsSmall (recentreTerm hh π ε X X' f)) (x y : Fin d →₀ ℕ) :
    h0.fiberSum Prod.snd (Finsupp.sumFinsuppEquivProdFinsupp.symm (x, y)) =
      fracPushTerm π X (hq.isBallFraction_coeff hh f y) x * y.prod fun i j => X' i ^ j := by
  classical
  rw [fracPushTerm, hq.map_isBallFraction_coeff hh π f x y]
  generalize hEdef : Finsupp.sumFinsuppEquivProdFinsupp.symm (x, y) = E
  have hE : E.degree = x.degree + y.degree := by
    rw [← hEdef]
    simp only [Finsupp.degree_eq_sum, Fintype.sum_sum_type,
      Finsupp.sumFinsuppEquivProdFinsupp_symm_inl, Finsupp.sumFinsuppEquivProdFinsupp_symm_inr]
  rw [IsSmall.fiberSum,
    IsSmall.hsum_eq_sum _ (s := (Finsupp.finite_of_degree_le E.degree).toFinset ×ˢ {E})]
  · rw [Finset.sum_product, prod_div_pow_eq, Finset.sum_div, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun g hg => ?_
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hg
    rw [Finset.sum_singleton, ite_eq_left rfl, recentreTerm, ← hEdef, prod_sumElim_pow, hEdef,
      pow_sub₀ _ hπh hg, hE]
    field_simp
    ring
  · rintro ⟨g, E'⟩ hi
    dsimp only
    split_ifs with hE'
    · subst E'
      have hg : g ∉ (Finsupp.finite_of_degree_le E.degree).toFinset := fun hg =>
        hi (Finset.mem_product.2 ⟨hg, Finset.mem_singleton_self _⟩)
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_le] at hg
      exact recentreTerm_eq_zero f hg
    · rfl

end Singularity.Charts
