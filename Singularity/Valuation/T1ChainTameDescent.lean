/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T1DescentAssembly
import Singularity.Valuation.T1DescentGrading

/-!
# The chain and the tame descent for Target T1

This file is part of the Lean proof of Target T1 (milestone S10). Target T1 is a case of local uniformization in characteristic `p`: a function field `K` of transcendence degree `r + 1` over an algebraically closed field `k` with a valuation of rank 1, residue field `k` and value group `ℤ ^ r`. The statement is `Singularity.LocalUniformizationDefectOneFinitelyGenerated`.

The file `Singularity/Valuation/T1DescentAssembly.lean` deduces Target T1 from eight named hypotheses. This file reduces two of them, `ChainExists` (Volume 9, Proposition 4.5.14, parts 2 and 3 of the handbook) and `TameDescent` (Proposition 4.6.2, with Proposition 4.5.14, part 1, and Proposition 4.6.4, parts 1 and 2), to the density `HenselizationDense` (Lemma 4.5.1) and to two smaller named hypotheses. The smaller hypotheses contain the Galois theory of the two propositions. The file proves the valuation theory: the values, the residues, the henselizations and the distances.

## The setting

We use the notation of `Singularity/Valuation/T1DescentAssembly.lean`. The field `Ω` is an algebraic closure of `K`, and `W` is a valuation subring of `Ω` with `W ∩ K = V`. The values of `x_1, ..., x_r ∈ K` are a basis of the value group, `n₀ ≥ 1`, and `y_i ^ n₀ = x_i`. We write `F^h` for the henselization of the image of `K` in `Ω`, `N` for the henselization of the image of `k(x, t)`, `K^h` for `k(x)^h` and `K'` for `k(y)^h`.

## Main results

* `Singularity.T1ChainTameDescent.chainExists_of_chainTower`: `HenselizationDense` and `ChainTower` give `ChainExists`.
* `Singularity.T1ChainTameDescent.tameDescent_of_tameComponent`: `HenselizationDense` and `TameComponent` give `TameDescent`.
* `Singularity.T1ChainTameDescent.exists_valuation_eq_of_mem_sup` (Lemma 4.5.4 and Lemma 4.5.5, part 1): each nonzero element of `F^h(y)` has the value of a Laurent monomial in `y`.
* `Singularity.T1ChainTameDescent.exists_sub_lt_one`: the residue field of `W` is `k`.
* `Singularity.T1ChainTameDescent.isCoordinate_initial` (Proposition 4.5.14, step (d) and part 3): `t` is a coordinate of `L_0 = N(y)` over `K'`.
* `Singularity.T1ChainTameDescent.isCoordinate_of_component` (Proposition 4.6.2, Steps 4 and 5, and Proposition 4.6.4, parts 1 and 2): if `y^a V` is a coordinate of `F^h(y)` over `K'` with `V ∈ F^h`, then `V` is a coordinate of `F^h` over `K^h`.
* `Singularity.T1ChainTameDescent.algebraicIndependent_of_isAlgebraic`: if `f_1, ..., f_n` are algebraically independent and algebraic over `k[g_1, ..., g_n]`, then `g_1, ..., g_n` are algebraically independent.

## The proof

The chain. The hypothesis `ChainTower` gives `n₀`, `y`, and a tower `N(y) = L_0 ⊆ ... ⊆ L_n = F^h(y)` of Artin-Schreier steps. The field `F^h(y)` is spanned over `F^h` by the monomials `y^a` with `0 ≤ a_i < n₀`, and the values of these monomials lie in different cosets of the value group of `F^h`. So each value of `F^h(y)` is the value of a Laurent monomial in `y`, which lies in `L_0`. The residue field of `W` is `k`. So each step `L_{i+1} / L_i` is immediate, and it is a defect step. The field `N(y)` is henselian and it is `k(y, t)^h`. Each value of `N(y)` is a value of `k(y)` and each residue is in `k`. The distance of `t` to `K'` is at most the distance of `t` to `K^h` by the cosets (Lemma 4.5.5, part 2), and the density gives the distance of `t` to `k(x)`.

The tame descent. The hypothesis `TameComponent` gives `a` and `V ∈ F^h` such that `y^a V` is a coordinate of `F^h(y)` over `K'`. Let `B = k(x, V)^h`. Then `B ⊆ F^h`, and `B(y)` is henselian and contains `k(y, y^a V)`, so `F^h ⊆ F^h(y) ⊆ B(y)`. The monomials are linearly independent over `F^h`, so `B = F^h` (Step 4 of Proposition 4.6.2). The values of `F^h` are values of `k(x)`, and the residues are in `k`. The distance of `V` to `K^h` is at most the distance of `y^a V` to `K'` minus the value of `y^a`. The algebraic independence of `x, V` comes from that of `y, y^a V` by the matroid of algebraic independence.

## The hypotheses

* `HenselizationDense` (Lemma 4.5.1) is a hypothesis of the main results. It is one of the eight hypotheses of `Singularity/Valuation/T1DescentAssembly.lean`.
* `ChainTower` (Proposition 4.5.14, steps (b), (c) and (e) of the proof): the Galois closure, the tame part and the chain of Artin-Schreier steps. It uses the standard facts (St1) to (St5).
* `TameComponent` (Proposition 4.6.2, Steps 1 to 3, with Lemma 4.6.1): one graded component of the coordinate is a coordinate.

## What is not proved

* `HenselizationDense`, `ChainTower` and `TameComponent` are not proved in this file.
* The merged module `Singularity.Valuation.T1TowerPGroup` proves the group theory of step (e) of Proposition 4.5.14 (the tower of a Galois `p`-extension), and `Singularity.Valuation.T1DescentAverage` proves the averaging of Steps 2 and 3 of Proposition 4.6.2. This file does not connect them to `ChainTower` and `TameComponent`. For this, one needs the Galois closure of `F^h(y)` over `N(y)`, the ramification theory (Lemma 4.5.16) and the conjugate coordinates (Step 1 of Proposition 4.6.2).
* Target T1 is not proved here.

## References

* The handbook, Volume 9, Section 4.5 (Lemmas 4.5.1, 4.5.4 and 4.5.5, Proposition 4.5.14) and Section 4.6 (Lemma 4.6.1, Propositions 4.6.2 and 4.6.4).
-/

open Polynomial IntermediateField

namespace Singularity

namespace T1ChainTameDescent

universe u

open T1DescentAssembly T1RationalChart T1LocalUniformization

/-! ### Algebraic independence -/

section Independence

variable {k Ω ι : Type*} [Field k] [Field Ω] [Algebra k Ω]

/-- An element of a subalgebra is algebraic over it. -/
theorem isAlgebraic_of_mem {R : Subalgebra k Ω} {a : Ω} (h : a ∈ R) : IsAlgebraic R a :=
  isAlgebraic_algebraMap (⟨a, h⟩ : R)

/-- **Algebraic independence by exchange.** Let `f_1, ..., f_n` be algebraically independent over `k`, and let each `f_i` be algebraic over `k[g_1, ..., g_n]`. Then `g_1, ..., g_n` are algebraically independent over `k`. The proof uses the matroid of algebraic independence: the rank of the set of the `g_i` is at least `n`, so the `g_i` are distinct and independent. -/
theorem algebraicIndependent_of_isAlgebraic [Finite ι] {f g : ι → Ω}
    (hf : AlgebraicIndependent k f)
    (hfg : ∀ i, IsAlgebraic (Algebra.adjoin k (Set.range g)) (f i)) :
    AlgebraicIndependent k g := by
  classical
  set M := AlgebraicIndependent.matroid k Ω with hM
  have hfin : (Set.range g).Finite := Set.finite_range g
  have hind : M.Indep (Set.range f) :=
    AlgebraicIndependent.matroid_indep_iff.2 hf.to_subtype_range
  have hcl : Set.range f ⊆ M.closure (Set.range g) := by
    rintro _ ⟨i, rfl⟩
    rw [hM, AlgebraicIndependent.matroid_closure_eq]
    exact hfg i
  have h1 : (Set.range f).encard = ENat.card ι := hf.injective.encard_range
  have h2 : (Set.range f).encard ≤ M.eRk (Set.range g) := by
    rw [← M.eRk_closure_eq]
    exact hind.encard_le_eRk_of_subset hcl
  have h3 : M.eRk (Set.range g) ≤ (Set.range g).encard := M.eRk_le_encard _
  have h4 : (Set.range g).encard ≤ ENat.card ι := by
    rw [← Set.image_univ, ← Set.encard_univ]
    exact Set.encard_image_le g _
  have h5 : ENat.card ι ≤ (Set.range g).encard := h1.symm.le.trans (h2.trans h3)
  have hinj : Function.Injective g := by
    have heq : (g '' Set.univ).encard = (Set.univ : Set ι).encard := by
      rw [Set.image_univ, Set.encard_univ]
      exact le_antisymm h4 h5
    exact Set.injOn_univ.1 (Set.finite_univ.injOn_of_encard_image_eq heq)
  have hgind : M.Indep (Set.range g) := by
    rw [Matroid.indep_iff_eRk_eq_encard_of_finite hfin]
    exact le_antisymm h3 (h4.trans (h1.symm.le.trans h2))
  exact (algebraicIndependent_subtype_range hinj).1
    (AlgebraicIndependent.matroid_indep_iff.1 hgind)

end Independence

/-! ### Laurent monomials -/

section Monomial

variable {F ι Γ₀ : Type*} [Field F] [Fintype ι] [LinearOrderedCommGroupWithZero Γ₀]

/-- The value of a Laurent monomial is the product of the powers of the values. -/
theorem valuation_laurentMonomial (v : Valuation F Γ₀) (z : ι → F) (a : ι → ℤ) :
    v (laurentMonomial z a) = ∏ i, v (z i) ^ a i := by
  rw [laurentMonomial, map_prod]
  exact Finset.prod_congr rfl fun i _ => map_zpow₀ v (z i) (a i)

/-- A multiple of the exponent gives a power of the Laurent monomial. -/
theorem laurentMonomial_nsmul {z : ι → F} (hz : ∀ i, z i ≠ 0) (a : ι → ℤ) (m : ℕ) :
    laurentMonomial z (m • a) = laurentMonomial z a ^ m := by
  induction m with
  | zero => rw [zero_smul, pow_zero, laurentMonomial_zero]
  | succ m ih => rw [succ_nsmul, laurentMonomial_add hz, ih, pow_succ]

/-- A Kummer monomial is a Laurent monomial. -/
theorem kummerMonomial_eq_laurentMonomial {n : ℕ} (z : ι → F) (b : ι → Fin n) :
    kummerMonomial z b = laurentMonomial z fun i => ((b i : ℕ) : ℤ) := by
  simp only [kummerMonomial, laurentMonomial, zpow_natCast]

/-- Free values give the injectivity hypothesis of `Singularity.valuation_monomial_ne_mul`. -/
theorem prod_zpow_injective {n : ℕ} {W : ValuationSubring F} {z : Fin n → F}
    (hz : ∀ i, z i ≠ 0) (h : HasFreeValues W z) :
    ∀ a b : Fin n → ℤ, ∏ i, W.valuation (z i) ^ a i = ∏ i, W.valuation (z i) ^ b i → a = b := by
  intro a b hab
  have h1 : W.valuation (laurentMonomial z (a - b)) = 1 := by
    rw [laurentMonomial_sub hz, map_div₀, valuation_laurentMonomial, valuation_laurentMonomial,
      hab, div_self]
    exact Finset.prod_ne_zero_iff.2 fun i _ =>
      zpow_ne_zero _ ((Valuation.ne_zero_iff _).2 (hz i))
  exact sub_eq_zero.1 (h _ h1)

end Monomial

/-! ### The residue of an algebraic element -/

section Residue

variable {k K L Γ₀ : Type*} [Field k] [Field K] [Field L] [LinearOrderedCommGroupWithZero Γ₀]
  [IsAlgClosed k] [Algebra K L]

/-- **The residue of an algebraic element.** Let `k` be algebraically closed, let `w` on `L` extend `v` on `K`, let `v (ι e) = 1` for `e ≠ 0`, and let each `c ∈ K` with `v c ≤ 1` have `e : k` with `v (c - ι e) < 1`. Let `u ∈ L` be algebraic over `K` with `w u ≤ 1`. Then some `e : k` has `w (u - ι e) < 1`.

Proof. Take a nonzero polynomial `P` with `P(u) = 0`, and divide it by a coefficient of the largest value. Then the coefficients `a_i` have `v a_i ≤ 1`, and one of them is `1`. Take `e_i : k` with `v (a_i - ι e_i) < 1`, and let `R = ∑ e_i X ^ i`. Then `R ≠ 0` and `w (R(u)) < 1`. The polynomial `R` splits over `k`, so `w (u - ι r) < 1` for some root `r`. -/
theorem exists_sub_lt_one_of_isAlgebraic {v : Valuation K Γ₀} {w : Valuation L Γ₀}
    (hv : ∀ a : K, w (algebraMap K L a) = v a) {ι : k →+* K}
    (hι : ∀ e : k, e ≠ 0 → v (ι e) = 1) (h : ∀ c : K, v c ≤ 1 → ∃ e : k, v (c - ι e) < 1)
    {u : L} (hu : IsAlgebraic K u) (hu1 : w u ≤ 1) :
    ∃ e : k, w (u - algebraMap K L (ι e)) < 1 := by
  classical
  obtain ⟨P, hP0, hPu⟩ := hu
  obtain ⟨n, hn, hmax⟩ := Finset.exists_max_image P.support (fun i => v (P.coeff i))
    (Polynomial.support_nonempty.2 hP0)
  have hc0 : P.coeff n ≠ 0 := Polynomial.mem_support_iff.1 hn
  have hvc0 : v (P.coeff n) ≠ 0 := (Valuation.ne_zero_iff v).2 hc0
  set a : ℕ → K := fun i => (P.coeff n)⁻¹ * P.coeff i with ha
  have ha1 : ∀ i, v (a i) ≤ 1 := by
    intro i
    simp only [ha]
    rw [map_mul, map_inv₀, inv_mul_le_iff₀ (zero_lt_iff.2 hvc0), mul_one]
    by_cases hi : i ∈ P.support
    · exact hmax i hi
    · rw [Polynomial.notMem_support_iff.1 hi, map_zero]
      exact zero_le
  have han : a n = 1 := by
    simp only [ha]
    exact inv_mul_cancel₀ hc0
  choose e he using fun i => h (a i) (ha1 i)
  set φ : k →+* L := (algebraMap K L).comp ι with hφ
  have hsum0 : ∑ i ∈ P.support, algebraMap K L (a i) * u ^ i = 0 := by
    have h' : (aeval u) P = ∑ i ∈ P.support, algebraMap K L (P.coeff i) * u ^ i := by
      rw [aeval_def, eval₂_eq_sum, Polynomial.sum_def]
    calc ∑ i ∈ P.support, algebraMap K L (a i) * u ^ i
        = algebraMap K L (P.coeff n)⁻¹ * (aeval u) P := by
          rw [h', Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [ha, map_mul]
          ring
      _ = 0 := by rw [hPu, mul_zero]
  set R : k[X] := ∑ i ∈ P.support, monomial i (e i) with hR
  have hRn : R.coeff n = e n := by
    rw [hR, finsetSum_coeff, Finset.sum_eq_single n]
    · rw [coeff_monomial, ite_eq_left rfl]
    · intro i _ hi
      rw [coeff_monomial, ite_eq_right hi]
    · intro hn'
      exact absurd hn hn'
  have hen : e n ≠ 0 := by
    intro h0
    have h1 := he n
    rw [h0, map_zero, sub_zero, han, map_one] at h1
    exact lt_irrefl _ h1
  have hR0 : R ≠ 0 := fun h0 => hen (by rw [← hRn, h0, coeff_zero])
  have hReval : R.eval₂ φ u = ∑ i ∈ P.support, φ (e i) * u ^ i := by
    rw [hR, eval₂_finsetSum]
    simp only [eval₂_monomial]
  have hRlt : w (R.eval₂ φ u) < 1 := by
    have hdiff : R.eval₂ φ u = -∑ i ∈ P.support, algebraMap K L (a i - ι (e i)) * u ^ i := by
      rw [hReval, ← sub_eq_zero, sub_neg_eq_add, ← Finset.sum_add_distrib]
      refine (Finset.sum_congr rfl fun i _ => ?_).trans hsum0
      rw [hφ, RingHom.comp_apply, map_sub]
      ring
    rw [hdiff, Valuation.map_neg]
    refine Valuation.map_sum_lt w one_ne_zero fun i _ => ?_
    rw [map_mul, hv, map_pow]
    calc v (a i - ι (e i)) * w u ^ i ≤ v (a i - ι (e i)) * 1 := by
          gcongr
          exact pow_le_one' hu1 i
      _ < 1 := by rw [mul_one]; exact he i
  have hsplit := C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := R))
  by_contra hne
  simp only [not_exists, not_lt] at hne
  have hge : 1 ≤ w (R.eval₂ φ u) := by
    rw [← hsplit, eval₂_mul, eval₂_C, eval₂_multiset_prod, Multiset.map_map, map_mul,
      map_multiset_prod, Multiset.map_map]
    have hlc : w (φ R.leadingCoeff) = 1 := by
      rw [hφ, RingHom.comp_apply, hv, hι _ (leadingCoeff_ne_zero.2 hR0)]
    rw [hlc, one_mul]
    refine Multiset.one_le_prod_of_one_le fun x hx => ?_
    obtain ⟨r, -, rfl⟩ := Multiset.mem_map.1 hx
    simp only [Function.comp_apply, eval₂_sub, eval₂_X, eval₂_C]
    exact hne r
  exact absurd hRlt (not_lt.2 hge)

end Residue

/-! ### Henselian fields -/

section Henselian

variable {k Ω : Type*} [Field k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] {W : ValuationSubring Ω}

/-- Let `N` be henselian and let `y_i ^ n₀ ∈ N` with `n₀ ≥ 1`. Then `N(y) = N ⊔ k(y)` is henselian (Section 3.45 of the handbook, fact (b)). -/
theorem isHenselianIn_sup {N : IntermediateField k Ω} (hN : IsHenselianIn W.valuation N)
    {n₀ r : ℕ} (hn₀ : 0 < n₀) {y : Fin r → Ω} (hyN : ∀ i, y i ^ n₀ ∈ N) :
    IsHenselianIn W.valuation (N ⊔ adjoin k (Set.range y)) := by
  rw [← restrictScalars_adjoin_eq_sup]
  have : Algebra.IsAlgebraic N (adjoin N (Set.range y)) := by
    refine isAlgebraic_adjoin fun z hz => ?_
    obtain ⟨i, rfl⟩ := hz
    refine IsAlgebraic.isIntegral ⟨X ^ n₀ - C ⟨y i ^ n₀, hyN i⟩, X_pow_sub_C_ne_zero hn₀ _, ?_⟩
    rw [map_sub, map_pow, aeval_X, aeval_C]
    exact sub_self _
  exact isHenselianIn_restrictScalars_of_isAlgebraic W.valuation hN _

end Henselian

/-! ### The values and the residues -/

section Values

variable {p r : ℕ} {k K Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field K]
  [Algebra k K] [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω]
  [IsScalarTower k K Ω] {V : ValuationSubring K} [Algebra k V] [IsScalarTower k V K]
  {W : ValuationSubring Ω}

omit [IsAlgClosed k] [IsAlgClosed Ω] [Algebra.IsAlgebraic K Ω] in
/-- The nonzero elements of `k` have the value 1. -/
theorem valuation_algebraMap_eq_one (hS : IsT1Setting r k K Ω V W) {e : k} (he : e ≠ 0) :
    W.valuation (algebraMap k Ω e) = 1 := by
  have h1 : V.valuation (algebraMap k K e) = 1 := by
    rw [IsScalarTower.algebraMap_apply k V K]
    exact (V.valuation_eq_one_iff _).1 ((IsUnit.mk0 e he).map (algebraMap k V))
  rw [IsScalarTower.algebraMap_apply k K Ω]
  exact (valuation_eq_one_iff_of_comap_eq hS.comap_eq _).1 h1

omit [IsAlgClosed k] [IsAlgClosed Ω] [Algebra.IsAlgebraic K Ω] in
/-- The residue field of `V` is `k`, in terms of `W`. -/
theorem exists_sub_lt_one_of_le_one (hS : IsT1Setting r k K Ω V W) (c : K)
    (hc : W.valuation (algebraMap K Ω c) ≤ 1) :
    ∃ e : k, W.valuation (algebraMap K Ω c - algebraMap k Ω e) < 1 := by
  have hc' : V.valuation c ≤ 1 := by
    have h := (valuation_le_iff_of_comap_eq hS.comap_eq c 1).2 (by rwa [map_one, map_one])
    rwa [map_one] at h
  rcases hc'.lt_or_eq with hlt | heq
  · refine ⟨0, ?_⟩
    rw [map_zero, sub_zero]
    have h := (valuation_lt_iff_of_comap_eq hS.comap_eq c 1).1 (by rwa [map_one])
    rwa [map_one, map_one] at h
  · obtain ⟨e, he⟩ := exists_valuation_sub_lt_one hS.data.residue_surjective heq
    refine ⟨e, ?_⟩
    have h := (valuation_lt_iff_of_comap_eq hS.comap_eq (c - algebraMap k K e) 1).1
      (by rwa [map_one])
    rwa [map_one, map_one, map_sub, ← IsScalarTower.algebraMap_apply k K Ω] at h

omit [IsAlgClosed Ω] in
/-- **The residue field of `W` is `k`.** Each `u ∈ Ω` with `w(u) ≤ 1` has `e ∈ k` with `w(u - e) < 1`. The field `Ω` is algebraic over `K`, and the residue field of `V` is `k`. -/
theorem exists_sub_lt_one (hS : IsT1Setting r k K Ω V W) {u : Ω} (hu : W.valuation u ≤ 1) :
    ∃ e : k, W.valuation (u - algebraMap k Ω e) < 1 := by
  obtain ⟨e, he⟩ := exists_sub_lt_one_of_isAlgebraic (v := W.valuation.comap (algebraMap K Ω))
    (w := W.valuation) (fun _ => rfl) (ι := algebraMap k K)
    (fun e he => by
      rw [Valuation.comap_apply, ← IsScalarTower.algebraMap_apply k K Ω]
      exact valuation_algebraMap_eq_one hS he)
    (fun c hc => by
      obtain ⟨e, he⟩ := exists_sub_lt_one_of_le_one hS c hc
      exact ⟨e, by rwa [Valuation.comap_apply, map_sub, ← IsScalarTower.algebraMap_apply k K Ω]⟩)
    (Algebra.IsAlgebraic.isAlgebraic u) hu
  exact ⟨e, by rwa [← IsScalarTower.algebraMap_apply k K Ω] at he⟩

omit [IsAlgClosed Ω] [Algebra.IsAlgebraic K Ω] in
/-- The roots `y_i` of the `x_i` are not zero. -/
theorem ne_zero_of_pow_eq {x : Fin r → K} (hx : IsValueBasis V x) {n₀ : ℕ} (hn₀ : 0 < n₀)
    {y : Fin r → Ω} (hy : ∀ i, y i ^ n₀ = algebraMap K Ω (x i)) (i : Fin r) : y i ≠ 0 := by
  intro h
  apply hx.ne_zero i
  apply (algebraMap K Ω).injective
  rw [map_zero, ← hy i, h, zero_pow hn₀.ne']

/-- **The values of the henselization** (Lemma 4.5.1). Each nonzero element of `F^h` has the value of an element of `F`. -/
theorem exists_eq_valuation_of_mem_henselization (hD : HenselizationDense.{u} p r)
    (hS : IsT1Setting r k K Ω V W) {F : IntermediateField k Ω} {z : Ω}
    (hz : z ∈ henselization W.valuation F) (hz0 : z ≠ 0) :
    ∃ c ∈ F, W.valuation z = W.valuation c := by
  obtain ⟨c, hc, hlt⟩ := hD k K Ω V W hS F z z hz hz0
  exact ⟨c, hc, (Valuation.map_eq_of_sub_lt _ (by rwa [Valuation.map_sub_swap])).symm⟩

/-- **The values of `F^h`.** Each nonzero element of `F^h` has the value of a Laurent monomial in the `x_i`. -/
theorem exists_valuation_eq_laurentMonomial (hD : HenselizationDense.{u} p r)
    (hS : IsT1Setting r k K Ω V W) {x : Fin r → K} (hx : IsValueBasis V x) {u : Ω}
    (hu : u ∈ henselization W.valuation (IsScalarTower.toAlgHom k K Ω).fieldRange) (hu0 : u ≠ 0) :
    ∃ a : Fin r → ℤ,
      W.valuation u = W.valuation (laurentMonomial (fun i => algebraMap K Ω (x i)) a) := by
  obtain ⟨c, hc, he⟩ := exists_eq_valuation_of_mem_henselization hD hS hu hu0
  obtain ⟨c', rfl⟩ := AlgHom.mem_fieldRange.1 hc
  have hc0 : c' ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero, Valuation.zero_iff] at he
    exact hu0 he
  obtain ⟨a, ha⟩ := hx.value c' hc0
  refine ⟨a, he.trans ?_⟩
  rw [← map_laurentMonomial (algebraMap K Ω) x a]
  exact (valuation_eq_iff_of_comap_eq hS.comap_eq _ _).1 ha

/-- The values of a subfield `N` of `F^h` are `n₀`-th powers of values of Laurent monomials in `y`. This is the hypothesis `hgen` of `Singularity.valuation_monomial_ne_mul` over `N`. -/
theorem valuation_eq_pow_of_le (hD : HenselizationDense.{u} p r) (hS : IsT1Setting r k K Ω V W)
    {x : Fin r → K} (hx : IsValueBasis V x) {n₀ : ℕ} {y : Fin r → Ω}
    (hy : ∀ i, y i ^ n₀ = algebraMap K Ω (x i)) {N : IntermediateField k Ω}
    (hN : N ≤ henselization W.valuation (IsScalarTower.toAlgHom k K Ω).fieldRange) :
    ∀ c : N, c ≠ 0 → ∃ a : Fin r → ℤ,
      W.valuation (algebraMap N Ω c) = (∏ i, W.valuation (y i) ^ a i) ^ n₀ := by
  intro c hc
  obtain ⟨a, ha⟩ := exists_valuation_eq_laurentMonomial hD hS hx (hN c.2)
    (fun h => hc (Subtype.ext h))
  refine ⟨a, ?_⟩
  rw [← valuation_laurentMonomial W.valuation y a, ← map_pow W.valuation,
    laurentMonomial_pow_eq (algebraMap K Ω) hy, map_laurentMonomial (algebraMap K Ω)]
  exact ha

/-- **The values of `F^h(y)`** (Lemma 4.5.4 and Lemma 4.5.5, part 1). Each nonzero element of `F^h(y) = F^h ⊔ k(y)` has the value of a Laurent monomial in `y`.

Proof. The element is `∑_a c_a y^a` with `c_a ∈ F^h` and `0 ≤ a_i < n₀`. The values of the terms lie in different cosets of the value group of `F^h`, so the value of the sum is the value of one term `c_b y^b`. The value of `c_b` is the value of `x^e = (y^e)^{n₀}`. -/
theorem exists_valuation_eq_of_mem_sup (hD : HenselizationDense.{u} p r)
    (hS : IsT1Setting r k K Ω V W) {x : Fin r → K} (hx : IsValueBasis V x) {n₀ : ℕ}
    (hn₀ : 0 < n₀) {y : Fin r → Ω} (hy : ∀ i, y i ^ n₀ = algebraMap K Ω (x i)) {u : Ω}
    (hu : u ∈ henselization W.valuation (IsScalarTower.toAlgHom k K Ω).fieldRange ⊔
      adjoin k (Set.range y)) (hu0 : u ≠ 0) :
    ∃ a : Fin r → ℤ, W.valuation u = W.valuation (laurentMonomial y a) := by
  classical
  have : NeZero n₀ := ⟨hn₀.ne'⟩
  set N := henselization W.valuation (IsScalarTower.toAlgHom k K Ω).fieldRange with hN
  have hxN : ∀ i, algebraMap K Ω (x i) ∈ N := fun i =>
    (isHenselizationIn_henselization W.valuation _).le (AlgHom.mem_fieldRange.2 ⟨x i, rfl⟩)
  have hyN : ∀ i, y i ^ n₀ ∈ Set.range (algebraMap N Ω) := fun i =>
    ⟨⟨y i ^ n₀, by rw [hy i]; exact hxN i⟩, rfl⟩
  have hy0 := ne_zero_of_pow_eq hx hn₀ hy
  have hinj := prod_zpow_injective hy0 (hasFreeValues_of_pow_eq hS.comap_eq hx hy)
  have hgen := valuation_eq_pow_of_le hD hS hx hy (le_refl N)
  rw [← restrictScalars_adjoin_eq_sup, mem_restrictScalars] at hu
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun N).1
    ((mem_adjoin_iff_mem_span_monomial hn₀.ne' y hyN u).1 hu)
  obtain ⟨b, -, hb⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun a => W.valuation (c a • kummerMonomial y a))
  have hsum : W.valuation (∑ a, c a • kummerMonomial y a) =
      W.valuation (c b • kummerMonomial y b) :=
    (valuation_sum_monomial_eq_sup' W.valuation y hy0 hinj hgen c).trans hb
  have hcb : c b ≠ 0 := by
    intro h
    rw [h, zero_smul, map_zero, Valuation.zero_iff] at hsum
    exact hu0 hsum
  obtain ⟨a, ha⟩ := exists_valuation_eq_laurentMonomial hD hS hx (c b).2
    (fun h => hcb (Subtype.ext h))
  refine ⟨n₀ • a + fun i => ((b i : ℕ) : ℤ), ?_⟩
  rw [hsum, laurentMonomial_add hy0, laurentMonomial_nsmul hy0,
    laurentMonomial_pow_eq (algebraMap K Ω) hy, map_laurentMonomial (algebraMap K Ω),
    Algebra.smul_def, map_mul, map_mul, kummerMonomial_eq_laurentMonomial]
  exact congrArg (· * _) ha

end Values

/-! ### The chain -/

section Chain

variable {p r : ℕ} {k K Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field K]
  [Algebra k K] [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω]
  [IsScalarTower k K Ω] {V : ValuationSubring K} [Algebra k V] [IsScalarTower k V K]
  {W : ValuationSubring Ω}

/-- **The distance of `t` to `K'`** (Proposition 4.5.14, step (d), with Lemma 4.5.5, part 2, and Lemma 4.5.1). Let the distance of `t` to `k(x)` be finite. Then the distance of `t` to `K' = k(y)^h` is finite.

Proof. Let `y₁ ∈ K` bound the distance of `t` to `k(x)`. Let `b ∈ K'`. The field `K^h(y)` is henselian and contains `k(y)`, so `b ∈ K^h(y)` and `b = ∑_a c_a y^a` with `c_a ∈ K^h`. The cosets give `w(t - c_0) ≤ w(t - b)`, in multiplicative notation. The density gives `d ∈ k(x)` with `w(c_0 - d) < w(y₁) ≤ w(t - d)`. So `w(y₁) ≤ w(t - d) = w(t - c_0) ≤ w(t - b)`. -/
theorem exists_distance_initial (hD : HenselizationDense.{u} p r) (hS : IsT1Setting r k K Ω V W)
    {x : Fin r → K} (hx : IsValueBasis V x) {t : K}
    (hdist : ∃ y : K, y ≠ 0 ∧ ∀ c ∈ adjoin k (Set.range x), V.valuation y ≤ V.valuation (t - c))
    {n₀ : ℕ} (hn₀ : 0 < n₀) {y : Fin r → Ω} (hy : ∀ i, y i ^ n₀ = algebraMap K Ω (x i)) :
    ∃ y₀ : Ω, y₀ ≠ 0 ∧ ∀ b ∈ henselization W.valuation (adjoin k (Set.range y)),
      W.valuation y₀ ≤ W.valuation (algebraMap K Ω t - b) := by
  classical
  have : NeZero n₀ := ⟨hn₀.ne'⟩
  obtain ⟨y₁, hy₁, hle⟩ := hdist
  set Fh := henselization W.valuation (IsScalarTower.toAlgHom k K Ω).fieldRange with hFh
  set X := adjoin k (Set.range fun i => algebraMap K Ω (x i)) with hX
  set H := henselization W.valuation X with hH
  have hmapx : (adjoin k (Set.range x)).map (IsScalarTower.toAlgHom k K Ω) = X := by
    rw [adjoin_map, ← Set.range_comp]
    rfl
  have hXF : X ≤ (IsScalarTower.toAlgHom k K Ω).fieldRange := by
    refine adjoin_le_iff.2 ?_
    rintro _ ⟨i, rfl⟩
    exact AlgHom.mem_fieldRange.2 ⟨x i, rfl⟩
  have hHF : H ≤ Fh := IsHenselizationIn.mono hXF (isHenselizationIn_henselization _ _)
    (isHenselizationIn_henselization _ _)
  have hyH : ∀ i, y i ^ n₀ ∈ H := fun i => by
    rw [hy i]
    exact (isHenselizationIn_henselization _ X).le (subset_adjoin k _ (Set.mem_range_self i))
  have hKy : henselization W.valuation (adjoin k (Set.range y)) ≤ H ⊔ adjoin k (Set.range y) :=
    (isHenselizationIn_henselization _ _).le_of_isHenselianIn _
      (isHenselianIn_sup (isHenselizationIn_henselization _ X).isHenselianIn hn₀ hyH)
      le_sup_right
  have hy0 := ne_zero_of_pow_eq hx hn₀ hy
  have hinj := prod_zpow_injective hy0 (hasFreeValues_of_pow_eq hS.comap_eq hx hy)
  have hc := valuation_monomial_ne_mul W.valuation y hy0 hinj
    (valuation_eq_pow_of_le hD hS hx hy (le_refl Fh))
  have htF : algebraMap K Ω t ∈ Fh :=
    (isHenselizationIn_henselization _ _).le (AlgHom.mem_fieldRange.2 ⟨t, rfl⟩)
  have hy₁' : algebraMap K Ω y₁ ≠ 0 := (map_ne_zero_iff _ (algebraMap K Ω).injective).2 hy₁
  refine ⟨algebraMap K Ω y₁, hy₁', fun b hb => ?_⟩
  have hb' := hKy hb
  rw [← restrictScalars_adjoin_eq_sup, mem_restrictScalars] at hb'
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun H).1
    ((mem_adjoin_iff_mem_span_monomial hn₀.ne' y (fun i => ⟨⟨_, hyH i⟩, rfl⟩) _).1 hb')
  have h1 : W.valuation (algebraMap K Ω t - c 0) ≤
      W.valuation (algebraMap K Ω t - ∑ a, c a • kummerMonomial y a) :=
    valuation_sub_le_of_cosets W.valuation y hc ⟨algebraMap K Ω t, htF⟩
      (fun a => ⟨c a, hHF (c a).2⟩)
  obtain ⟨d, hd, hlt⟩ := hD k K Ω V W hS X (c 0) (algebraMap K Ω y₁) (c 0).2 hy₁'
  rw [← hmapx] at hd
  obtain ⟨d', hd', rfl⟩ := (IntermediateField.mem_map _).1 hd
  have hlt' : W.valuation (c 0 - algebraMap K Ω d') < W.valuation (algebraMap K Ω y₁) := hlt
  have h3 : W.valuation (algebraMap K Ω y₁) ≤ W.valuation (algebraMap K Ω t - algebraMap K Ω d') := by
    have h := (valuation_le_iff_of_comap_eq hS.comap_eq _ _).1 (hle d' hd')
    rwa [map_sub] at h
  have h4 : W.valuation (algebraMap K Ω t - c 0) =
      W.valuation (algebraMap K Ω t - algebraMap K Ω d') := by
    have he : algebraMap K Ω t - c 0 =
        (algebraMap K Ω t - algebraMap K Ω d') - (c 0 - algebraMap K Ω d') := by ring
    rw [he]
    exact Valuation.map_sub_eq_of_lt_left _ (hlt'.trans_le h3)
  calc W.valuation (algebraMap K Ω y₁)
      ≤ W.valuation (algebraMap K Ω t - algebraMap K Ω d') := h3
    _ = W.valuation (algebraMap K Ω t - c 0) := h4.symm
    _ ≤ _ := h1

/-- **The first field of the chain** (Proposition 4.5.14, step (d) and part 3). Let `N = k(x, t)^h`. Then `t` is a coordinate of `L_0 = N(y)` over `K' = k(y)^h`.

Proof. The field `N(y)` is henselian and contains `k(y, t)`. A henselian field that contains `k(y, t)` contains `x_i = y_i ^ n₀`, so it contains `N` and `N(y)`. So `N(y) = k(y, t)^h`. The elements `t, y` are algebraically independent because `t, x` are, and `x_i = y_i ^ n₀`. The values of `N(y) ⊆ F^h(y)` are values of Laurent monomials in `y` (`exists_valuation_eq_of_mem_sup`), and the residues are in `k` (`exists_sub_lt_one`). The distance is finite by `exists_distance_initial`. -/
theorem isCoordinate_initial (hD : HenselizationDense.{u} p r) (hS : IsT1Setting r k K Ω V W)
    {x : Fin r → K} (hx : IsValueBasis V x) {t : K}
    (hind : AlgebraicIndependent k (fun o : Option (Fin r) => o.elim t x))
    (hdist : ∃ y : K, y ≠ 0 ∧ ∀ c ∈ adjoin k (Set.range x), V.valuation y ≤ V.valuation (t - c))
    {n₀ : ℕ} (hn₀ : 0 < n₀) {y : Fin r → Ω} (hy : ∀ i, y i ^ n₀ = algebraMap K Ω (x i)) :
    IsCoordinate k W y (henselization W.valuation
      ((adjoin k (insert t (Set.range x))).map (IsScalarTower.toAlgHom k K Ω)) ⊔
        adjoin k (Set.range y)) (algebraMap K Ω t) := by
  set N := henselization W.valuation
    ((adjoin k (insert t (Set.range x))).map (IsScalarTower.toAlgHom k K Ω)) with hN
  have hmap := map_adjoin_insert_range (IsScalarTower.toAlgHom k K Ω) x t
  have hE : (adjoin k (insert t (Set.range x))).map (IsScalarTower.toAlgHom k K Ω) ≤ N :=
    (isHenselizationIn_henselization _ _).le
  have htN : algebraMap K Ω t ∈ N := hE (by
    rw [hmap]
    exact subset_adjoin k _ (Set.mem_insert _ _))
  have hxN : ∀ i, algebraMap K Ω (x i) ∈ N := fun i => hE (by
    rw [hmap]
    exact subset_adjoin k _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
  have hyN : ∀ i, y i ^ n₀ ∈ N := fun i => by
    rw [hy i]
    exact hxN i
  have hNF : N ≤ henselization W.valuation (IsScalarTower.toAlgHom k K Ω).fieldRange := by
    refine IsHenselizationIn.mono ?_ (isHenselizationIn_henselization _ _)
      (isHenselizationIn_henselization _ _)
    intro z hz
    obtain ⟨e, -, rfl⟩ := (IntermediateField.mem_map _).1 hz
    exact AlgHom.mem_fieldRange.2 ⟨e, rfl⟩
  have hhens := isHenselianIn_sup (isHenselizationIn_henselization W.valuation
    ((adjoin k (insert t (Set.range x))).map (IsScalarTower.toAlgHom k K Ω))).isHenselianIn
    hn₀ hyN
  have hL0 : N ⊔ adjoin k (Set.range y) ≤
      henselization W.valuation (IsScalarTower.toAlgHom k K Ω).fieldRange ⊔
        adjoin k (Set.range y) :=
    sup_le_sup_right hNF _
  refine ⟨?_, ?_, ?_, ?_, exists_distance_initial hD hS hx hdist hn₀ hy⟩
  · refine algebraicIndependent_of_isAlgebraic
      (hind.map (f := IsScalarTower.toAlgHom k K Ω)
        (fun a _ b _ h => (algebraMap K Ω).injective h)) fun o => ?_
    cases o with
    | none => exact isAlgebraic_of_mem (Algebra.subset_adjoin (Set.mem_range_self none))
    | some i =>
      show IsAlgebraic _ (algebraMap K Ω (x i))
      rw [← hy i]
      exact isAlgebraic_of_mem (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_range_self (some i))) _)
  · refine (henselization_eq_iff _ _ _).2 ⟨?_, hhens, ?_⟩
    · refine adjoin_le_iff.2 (Set.insert_subset_iff.2 ⟨(le_sup_left : N ≤ N ⊔ _) htN, ?_⟩)
      rintro _ ⟨i, rfl⟩
      exact (le_sup_right : adjoin k (Set.range y) ≤ N ⊔ _) (subset_adjoin k _ (Set.mem_range_self i))
    · intro E hE hle
      have hyE : ∀ i, y i ∈ E := fun i =>
        hle (subset_adjoin k _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
      have htE : algebraMap K Ω t ∈ E := hle (subset_adjoin k _ (Set.mem_insert _ _))
      refine sup_le ((isHenselizationIn_henselization _ _).le_of_isHenselianIn E hE ?_) ?_
      · rw [hmap]
        refine adjoin_le_iff.2 (Set.insert_subset_iff.2 ⟨htE, ?_⟩)
        rintro _ ⟨i, rfl⟩
        show algebraMap K Ω (x i) ∈ E
        rw [← hy i]
        exact pow_mem (hyE i) _
      · refine adjoin_le_iff.2 ?_
        rintro _ ⟨i, rfl⟩
        exact hyE i
  · intro u hu hu0
    obtain ⟨a, ha⟩ := exists_valuation_eq_of_mem_sup hD hS hx hn₀ hy (hL0 hu) hu0
    exact ⟨_, (isHenselizationIn_henselization _ _).le (laurentMonomial_mem_adjoin (k := k) y a),
      ha⟩
  · intro u _ hu
    obtain ⟨e, he⟩ := exists_sub_lt_one hS hu.le
    exact ⟨_, IntermediateField.algebraMap_mem _ e, he⟩

end Chain

/-! ### The hypotheses -/

section Hypotheses

/-- **The tower of the chain** (Volume 9, Proposition 4.5.14, part 2 of the handbook, steps (b), (c) and (e) of the proof). In the setting of `Singularity.T1DescentAssembly.ChainExists`, there are `n₀ ≥ 1` prime to `p`, `y_1, ..., y_r ∈ Ω` with `y_i ^ n₀ = x_i`, and a tower `N(y) = L_0 ⊆ L_1 ⊆ ... ⊆ L_n = F^h(y)` with `L_{i+1} = L_i(θ_i)`, `θ_i ^ p - θ_i ∈ L_i` and `θ_i ∉ L_i`. Here `N = k(x, t)^h` and `F^h` is the henselization of the image of `K`.

The hypothesis does not ask that the steps are immediate, and it does not ask for the coordinate. `chainExists_of_chainTower` proves these parts.

The proof in the handbook. (b) Let `M_1` be the Galois closure of `F^h` over `N`. It exists because `F^h / N` is finite and separable (part 1). By (St1) (Lemma 4.5.16, the ramification character) the `p`-Sylow subgroup `P` of `G_1 = Gal(M_1 / N)` is normal, and `G_1 / P` is abelian of an order `n₀` prime to `p`. Let `E_1 = M_1 ^ P`. (c) By Kummer theory (St2) and Hensel's lemma for 1-units (St4), `E_1 ⊆ N(y)`. (e) The group `Q_0 = Gal(M_1(y) / N(y))` embeds into `P`, so it is a `p`-group. A chain of subgroups from `Gal(M_1(y) / F^h(y))` up to `Q_0` with steps of index `p` (St5) gives the tower, and Artin-Schreier theory (St3) gives the `θ_i`. The module `Singularity.Valuation.T1TowerPGroup` proves (St5) with (St3) (`Singularity.exists_artinSchreier_tower_le_of_isPGroup`). The Galois closure, (St1), (St2) and (St4) are not in Lean. -/
def ChainTower (p r : ℕ) : Prop :=
  ∀ (k K Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K] [Field Ω]
    [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K] (W : ValuationSubring Ω),
    IsT1Setting r k K Ω V W → ∀ (x : Fin r → K) (t : K), IsValueBasis V x →
      AlgebraicIndependent k (fun o : Option (Fin r) => o.elim t x) →
      Algebra.IsSeparable (adjoin k (insert t (Set.range x))) K →
      (∃ y : K, y ≠ 0 ∧ ∀ c ∈ adjoin k (Set.range x), V.valuation y ≤ V.valuation (t - c)) →
        ∃ (n₀ : ℕ) (y : Fin r → Ω) (n : ℕ) (θ : ℕ → Ω) (L : ℕ → IntermediateField k Ω),
          0 < n₀ ∧ n₀.Coprime p ∧ (∀ i, y i ^ n₀ = algebraMap K Ω (x i)) ∧
          L 0 = henselization W.valuation
            ((adjoin k (insert t (Set.range x))).map (IsScalarTower.toAlgHom k K Ω)) ⊔
              adjoin k (Set.range y) ∧
          (∀ i < n, θ i ^ p - θ i ∈ L i ∧ θ i ∉ L i ∧ L (i + 1) = L i ⊔ adjoin k {θ i}) ∧
          L n = henselization W.valuation (IsScalarTower.toAlgHom k K Ω).fieldRange ⊔
            adjoin k (Set.range y)

/-- **The graded component** (Volume 9, Proposition 4.6.2 of the handbook, Steps 1 to 3, with Lemma 4.6.1). In the setting of `Singularity.T1DescentAssembly.TameDescent`, let `θ` be a coordinate of `M = F^h(y)` over `K' = k(y)^h`. Then there are `a` and `V ∈ F^h` such that `y^a V` is a coordinate of `M` over `K'`.

In the handbook `y^a V` is the component `T_a` of the coordinate `T = θ`, and `V = y^{-a} T_a`. The hypothesis does not ask for `F^h = k(x, V)^h` or for the distance of `V`. `tameDescent_of_tameComponent` proves these parts (Steps 4 and 5 of Proposition 4.6.2, and Proposition 4.6.4, parts 1 and 2).

The proof in the handbook. Let `G = Gal(K' / K^h)`, and let `χ_a` be its characters. Lemma 4.6.1: for `u ∈ M` the component `u_a = |G|^{-1} ∑_σ χ_a(σ)^{-1} σ(u)` has `y^{-a} u_a ∈ F^h`, and `∑_a u_a = u`. Step 1: each conjugate `σ T` is a coordinate of `M` over `K'` with the same distance `λ'`, and Lemmas 4.5.8 and 4.5.11 give `P_σ ∈ K'[X]` with `v(σ T - P_σ(T)) > λ'` and `β_1(P_σ) = 0`. Step 2: the average `P_(a)` of the `P_σ` has `β_1(P_(a)) = 0` for some `a`, so `P_(a)(T)` is a coordinate (Lemma 4.5.10). Step 3: `v(T_a - P_(a)(T)) > λ'`, so `T_a` is a coordinate (Lemma 4.5.18). The module `Singularity.Valuation.T1DescentAverage` proves the averaging of Steps 2 and 3. Step 1, Lemmas 4.5.8, 4.5.10, 4.5.11 and 4.5.18, and the action of `G` on `M` are not in Lean. -/
def TameComponent (p r : ℕ) : Prop :=
  ∀ (k K Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K] [Field Ω]
    [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K] (W : ValuationSubring Ω),
    IsT1Setting r k K Ω V W → ∀ (x : Fin r → K) (n₀ : ℕ) (y : Fin r → Ω) (θ : Ω),
      IsValueBasis V x → 0 < n₀ → n₀.Coprime p → (∀ i, y i ^ n₀ = algebraMap K Ω (x i)) →
      IsCoordinate k W y (henselization W.valuation (IsScalarTower.toAlgHom k K Ω).fieldRange ⊔
        adjoin k (Set.range y)) θ →
        ∃ (a : Fin r → ℕ) (s : Ω),
          s ∈ henselization W.valuation (IsScalarTower.toAlgHom k K Ω).fieldRange ∧
          IsCoordinate k W y (henselization W.valuation (IsScalarTower.toAlgHom k K Ω).fieldRange ⊔
            adjoin k (Set.range y)) ((∏ i, y i ^ a i) * s)

end Hypotheses

/-! ### The reductions -/

section Reductions

variable {p r : ℕ} {k K Ω : Type u} [Field k] [IsAlgClosed k] [CharP k p] [Field K]
  [Algebra k K] [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω]
  [IsScalarTower k K Ω] {V : ValuationSubring K} [Algebra k V] [IsScalarTower k V K]
  {W : ValuationSubring Ω}

/-- **The chain** (Volume 9, Proposition 4.5.14, parts 2 and 3 of the handbook). The density `HenselizationDense` and the tower `ChainTower` give `ChainExists`.

Proof. The tower gives `n₀`, `y` and the fields `L_i`. The element `t` is a coordinate of `L_0` (`isCoordinate_initial`). Each `L_{i+1}` lies in `L_n = F^h(y)`, so each value of `L_{i+1}` is the value of a Laurent monomial in `y` (`exists_valuation_eq_of_mem_sup`), and this monomial lies in `L_0 ⊆ L_i`. Each residue is in `k` (`exists_sub_lt_one`). So each step is immediate. -/
theorem chainExists_of_chainTower (hD : HenselizationDense.{u} p r) (hT : ChainTower.{u} p r) :
    ChainExists.{u} p r := by
  intro k K Ω _ _ _ _ _ _ _ _ _ _ _ V _ _ W hS x t hx hind hsep hdist
  obtain ⟨n₀, y, n, θ, L, hn₀, hcop, hy, hL0, hstep, hLn⟩ :=
    hT k K Ω V W hS x t hx hind hsep hdist
  have hle : ∀ j, j ≤ n → ∀ i, i ≤ j → L i ≤ L j := by
    intro j
    induction j with
    | zero =>
      intro _ i hi
      obtain rfl := Nat.le_zero.1 hi
      exact le_rfl
    | succ j ih =>
      intro hj i hi
      rcases hi.lt_or_eq with hi | rfl
      · rw [(hstep j (by omega)).2.2]
        exact (ih (by omega) i (by omega)).trans le_sup_left
      · exact le_rfl
  refine ⟨n₀, y, n, θ, L, hn₀, hcop, hy, ?_, fun i hi => ?_, hLn⟩
  · rw [hL0]
    exact isCoordinate_initial hD hS hx hind hdist hn₀ hy
  obtain ⟨has, hnot, hsucc⟩ := hstep i hi
  have hY : adjoin k (Set.range y) ≤ L i := by
    refine le_trans ?_ (hle i hi.le 0 (Nat.zero_le _))
    rw [hL0]
    exact le_sup_right
  have hLn' : L (i + 1) ≤ henselization W.valuation (IsScalarTower.toAlgHom k K Ω).fieldRange ⊔
      adjoin k (Set.range y) := by
    rw [← hLn]
    exact hle n le_rfl (i + 1) hi
  refine ⟨⟨has, hnot, fun u hu hu0 => ?_, fun u _ hu1 => ?_⟩, hsucc⟩
  · rw [← hsucc] at hu
    obtain ⟨a, ha⟩ := exists_valuation_eq_of_mem_sup hD hS hx hn₀ hy (hLn' hu) hu0
    exact ⟨_, hY (laurentMonomial_mem_adjoin (k := k) y a), ha⟩
  · obtain ⟨e, he⟩ := exists_sub_lt_one hS hu1.le
    exact ⟨_, IntermediateField.algebraMap_mem _ e, he⟩

/-- **The descent of the coordinate** (Volume 9, Proposition 4.6.2, Steps 4 and 5, and Proposition 4.6.4, parts 1 and 2 of the handbook). Let `V ∈ F^h`, and let `y^a V` be a coordinate of `F^h(y)` over `K' = k(y)^h`. Then `V` is a coordinate of `F^h` over `K^h = k(x)^h`.

Proof. Let `B = k(x, V)^h`. Then `B ⊆ F^h`, since `F^h` is henselian. The field `B(y)` is henselian and contains `k(y, y^a V)`, so it contains `F^h(y) = k(y, y^a V)^h` and `F^h`. The monomials `y^b` with `0 ≤ b_i < n₀` are linearly independent over `F^h` (the cosets), so `B = F^h` (`Singularity.eq_of_le_of_le_adjoin_of_linearIndependent`). The values of `F^h` are values of Laurent monomials in `x`, and the residues are in `k`. For `c ∈ K^h ⊆ K'` we have `y^a c ∈ K'`, so `w(y₀) ≤ w(y^a) w(V - c)` if `y₀` bounds the distance of `y^a V` to `K'`. The elements `x, V` are algebraically independent because `y, y^a V` are and each of them is algebraic over `k[x, V]`. -/
theorem isCoordinate_of_component (hD : HenselizationDense.{u} p r)
    (hS : IsT1Setting r k K Ω V W) {x : Fin r → K} (hx : IsValueBasis V x) {n₀ : ℕ}
    (hn₀ : 0 < n₀) {y : Fin r → Ω} (hy : ∀ i, y i ^ n₀ = algebraMap K Ω (x i)) {a : Fin r → ℕ}
    {s : Ω} (hs : s ∈ henselization W.valuation (IsScalarTower.toAlgHom k K Ω).fieldRange)
    (hT : IsCoordinate k W y (henselization W.valuation (IsScalarTower.toAlgHom k K Ω).fieldRange ⊔
      adjoin k (Set.range y)) ((∏ i, y i ^ a i) * s)) :
    IsCoordinate k W (fun i => algebraMap K Ω (x i))
      (henselization W.valuation (IsScalarTower.toAlgHom k K Ω).fieldRange) s := by
  classical
  set Fh := henselization W.valuation (IsScalarTower.toAlgHom k K Ω).fieldRange with hFh
  set m : Ω := ∏ i, y i ^ a i with hm
  have hy0 := ne_zero_of_pow_eq hx hn₀ hy
  have hm0 : m ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hy0 i)
  have hxF : ∀ i, algebraMap K Ω (x i) ∈ Fh := fun i =>
    (isHenselizationIn_henselization _ _).le (AlgHom.mem_fieldRange.2 ⟨x i, rfl⟩)
  have hFhens : IsHenselianIn W.valuation Fh := (isHenselizationIn_henselization _ _).isHenselianIn
  have hmY : m ∈ adjoin k (Set.range y) :=
    prod_mem fun i _ => pow_mem (subset_adjoin k _ (Set.mem_range_self i)) _
  set E := adjoin k (insert s (Set.range fun i => algebraMap K Ω (x i))) with hE
  set B := henselization W.valuation E with hB
  have hEB : E ≤ B := (isHenselizationIn_henselization _ _).le
  have hsB : s ∈ B := hEB (subset_adjoin k _ (Set.mem_insert _ _))
  have hxB : ∀ i, algebraMap K Ω (x i) ∈ B := fun i =>
    hEB (subset_adjoin k _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
  have hyB : ∀ i, y i ^ n₀ ∈ B := fun i => by
    rw [hy i]
    exact hxB i
  have hBF : B ≤ Fh := by
    refine (isHenselizationIn_henselization _ _).le_of_isHenselianIn Fh hFhens ?_
    refine adjoin_le_iff.2 (Set.insert_subset_iff.2 ⟨hs, ?_⟩)
    rintro _ ⟨i, rfl⟩
    exact hxF i
  have hinj := prod_zpow_injective hy0 (hasFreeValues_of_pow_eq hS.comap_eq hx hy)
  have hBeq : B = Fh := by
    refine eq_of_le_of_le_adjoin_of_linearIndependent hBF hn₀.ne' y hyB ?_
      (linearIndependent_monomial_of_free W.valuation y hy0 hinj
        (valuation_eq_pow_of_le hD hS hx hy (le_refl Fh)))
    rw [restrictScalars_adjoin_eq_sup]
    have hMle : Fh ⊔ adjoin k (Set.range y) ≤ B ⊔ adjoin k (Set.range y) := by
      rw [← hT.henselization_eq]
      refine (isHenselizationIn_henselization _ _).le_of_isHenselianIn _
        (isHenselianIn_sup (isHenselizationIn_henselization _ _).isHenselianIn hn₀ hyB) ?_
      refine adjoin_le_iff.2 (Set.insert_subset_iff.2 ⟨?_, ?_⟩)
      · exact mul_mem ((le_sup_right : adjoin k (Set.range y) ≤ B ⊔ _) hmY)
          ((le_sup_left : B ≤ B ⊔ _) hsB)
      · rintro _ ⟨i, rfl⟩
        exact (le_sup_right : adjoin k (Set.range y) ≤ B ⊔ _) (subset_adjoin k _ (Set.mem_range_self i))
    exact le_sup_left.trans hMle
  have hXY : Set.range (fun i => algebraMap K Ω (x i)) ⊆ adjoin k (Set.range y) := by
    rintro _ ⟨i, rfl⟩
    show algebraMap K Ω (x i) ∈ adjoin k (Set.range y)
    rw [← hy i]
    exact pow_mem (subset_adjoin k _ (Set.mem_range_self i)) _
  refine ⟨?_, hBeq, ?_, ?_, ?_⟩
  · refine algebraicIndependent_of_isAlgebraic hT.algebraicIndependent fun o => ?_
    have hyA : ∀ i, IsAlgebraic (Algebra.adjoin k (Set.range fun o : Option (Fin r) =>
        o.elim s fun i => algebraMap K Ω (x i))) (y i) := fun i =>
      IsAlgebraic.of_pow hn₀ (by
        rw [hy i]
        exact isAlgebraic_of_mem (Algebra.subset_adjoin (Set.mem_range_self (some i))))
    cases o with
    | none =>
      show IsAlgebraic _ (m * s)
      refine IsAlgebraic.mul ?_ (isAlgebraic_of_mem (Algebra.subset_adjoin (Set.mem_range_self none)))
      exact (Subalgebra.algebraicClosure _ Ω).prod_mem fun i _ =>
        (Subalgebra.algebraicClosure _ Ω).pow_mem (hyA i) _
    | some i => exact hyA i
  · intro u hu hu0
    obtain ⟨b, hb⟩ := exists_valuation_eq_laurentMonomial hD hS hx hu hu0
    exact ⟨_, (isHenselizationIn_henselization _ _).le (laurentMonomial_mem_adjoin (k := k) _ b),
      hb⟩
  · intro u _ hu
    obtain ⟨e, he⟩ := exists_sub_lt_one hS hu.le
    exact ⟨_, IntermediateField.algebraMap_mem _ e, he⟩
  · obtain ⟨y₀, hy₀, hd⟩ := hT.distance
    refine ⟨y₀ / m, div_ne_zero hy₀ hm0, fun b hb => ?_⟩
    have hKK : henselization W.valuation (adjoin k (Set.range fun i => algebraMap K Ω (x i))) ≤
        henselization W.valuation (adjoin k (Set.range y)) :=
      IsHenselizationIn.mono (adjoin_le_iff.2 hXY) (isHenselizationIn_henselization _ _)
        (isHenselizationIn_henselization _ _)
    have hmb : m * b ∈ henselization W.valuation (adjoin k (Set.range y)) :=
      mul_mem ((isHenselizationIn_henselization _ _).le hmY) (hKK hb)
    have h1 := hd _ hmb
    rw [← mul_sub, map_mul] at h1
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hm0)), mul_comm]
    exact h1

/-- **The tame descent** (Volume 9, Proposition 4.6.2, with Proposition 4.6.4, parts 1 and 2 of the handbook). The density `HenselizationDense` and the graded component `TameComponent` give `TameDescent`. -/
theorem tameDescent_of_tameComponent (hD : HenselizationDense.{u} p r)
    (hC : TameComponent.{u} p r) : TameDescent.{u} p r := by
  intro k K Ω _ _ _ _ _ _ _ _ _ _ _ V _ _ W hS x n₀ y θ hx hn₀ hcop hy hθ
  obtain ⟨a, s, hs, hT⟩ := hC k K Ω V W hS x n₀ y θ hx hn₀ hcop hy hθ
  exact ⟨s, isCoordinate_of_component hD hS hx hn₀ hy hs hT⟩

end Reductions

end T1ChainTameDescent

end Singularity
