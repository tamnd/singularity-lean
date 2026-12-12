/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.SkewCoords
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Additive polynomials and their column matrices

The columns in item P3 of Lemma AB (Statement C, issue #1435) record a reduced letter of the
non-tight block, an affine `p`-additive map `κ^e → κ^e`, as a matrix over `κ{τ}` whose entry
`(i, k)` is `Σ_j a_{ikj} τ^j`, with `a_{ikj}` the coefficient of `u_k^{p^j}` in component `i`.

## Main results

* `AbsorbingWord.IsPAdditive.bind₁`: substitution keeps affine `p`-additivity.
* `AbsorbingWord.colMatrix_bind₁`: `colMatrix (s ∘ r) = colMatrix s * colMatrix r`.
* `AbsorbingWord.colMatrix_twist`: `colMatrix (twist χ s) = D_χ * colMatrix s * D_χ⁻¹`.
-/

namespace Singularity.Charts.AbsorbingWord

open MvPolynomial

variable {κ : Type*} [Field κ] {p e : ℕ}

/-- **CA1-1.** A polynomial is affine `p`-additive if its support lies in
`{0} ∪ {single k (p ^ j)}`. -/
def IsPAdditive (p : ℕ) (r : MvPolynomial (Fin e) κ) : Prop :=
  ∀ m ∈ r.support, m = 0 ∨ ∃ k j, m = Finsupp.single k (p ^ j)

theorem single_pow_eq_single_pow_iff (hp1 : 1 < p) {k k' : Fin e} {j j' : ℕ} :
    Finsupp.single k (p ^ j) = Finsupp.single k' (p ^ j') ↔ k = k' ∧ j = j' := by
  rw [Finsupp.single_eq_single_iff]
  refine ⟨fun h => ?_, fun h => Or.inl ⟨h.1, h.2 ▸ rfl⟩⟩
  rcases h with ⟨h1, h2⟩ | ⟨h1, _⟩
  · exact ⟨h1, Nat.pow_right_injective hp1 h2⟩
  · exact absurd h1 (pow_ne_zero _ (by omega))

namespace IsPAdditive

theorem of_coeff {r : MvPolynomial (Fin e) κ}
    (h : ∀ m, r.coeff m ≠ 0 → m = 0 ∨ ∃ k j, m = Finsupp.single k (p ^ j)) : IsPAdditive p r :=
  fun m hm => h m (mem_support_iff.1 hm)

theorem add {f g : MvPolynomial (Fin e) κ} (hf : IsPAdditive p f) (hg : IsPAdditive p g) :
    IsPAdditive p (f + g) := fun m hm => by
  classical
  rcases Finset.mem_union.1 (support_add hm) with h | h
  exacts [hf m h, hg m h]

theorem sum {ι : Type*} (t : Finset ι) {f : ι → MvPolynomial (Fin e) κ}
    (h : ∀ i ∈ t, IsPAdditive p (f i)) : IsPAdditive p (∑ i ∈ t, f i) := fun m hm => by
  classical
  obtain ⟨i, hi, hm⟩ := Finset.mem_biUnion.1 (support_sum hm)
  exact h i hi m hm

theorem C_mul {f : MvPolynomial (Fin e) κ} (hf : IsPAdditive p f) (a : κ) :
    IsPAdditive p (C a * f) :=
  of_coeff fun m hm => hf m (mem_support_iff.2 (right_ne_zero_of_mul (by rwa [← coeff_C_mul])))

end IsPAdditive

theorem isPAdditive_C (a : κ) : IsPAdditive p (C a : MvPolynomial (Fin e) κ) :=
  IsPAdditive.of_coeff fun m hm => by
    classical
    rw [coeff_C] at hm
    split_ifs at hm with h
    exacts [Or.inl h.symm, absurd rfl hm]

theorem isPAdditive_C_mul_X_pow (b : κ) (k : Fin e) (j : ℕ) :
    IsPAdditive p (C b * X k ^ p ^ j : MvPolynomial (Fin e) κ) :=
  IsPAdditive.of_coeff fun m hm => by
    classical
    rw [coeff_C_mul, coeff_X_pow] at hm
    split_ifs at hm with h
    exacts [Or.inr ⟨k, j, h.symm⟩, absurd (mul_zero b) hm]

/-- The explicit form of an affine `p`-additive polynomial of total degree below `p ^ N`. -/
theorem IsPAdditive.eq_sum (hp1 : 1 < p) {r : MvPolynomial (Fin e) κ} (hr : IsPAdditive p r)
    {N : ℕ} (hN : r.totalDegree < p ^ N) :
    r = C (r.coeff 0) +
      ∑ k, ∑ j ∈ Finset.range N, C (r.coeff (Finsupp.single k (p ^ j))) * X k ^ p ^ j := by
  have hp0 : p ≠ 0 := by omega
  ext m
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C, coeff_sum, coeff_C_mul,
    coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hm : r.coeff m = 0
  · rw [hm, Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun j _ => ?_, add_zero]
    all_goals
      split_ifs with h
      · subst h
        simp [hm]
      · rfl
  rcases hr m (mem_support_iff.2 hm) with rfl | ⟨k₀, j₀, rfl⟩
  · simp [Finsupp.single_eq_zero, hp0]
  have hj₀ : j₀ < N := by
    have h := le_totalDegree (mem_support_iff.2 hm)
    rw [Finsupp.sum_single_index rfl] at h
    exact (Nat.pow_lt_pow_iff_right hp1).1 (h.trans_lt hN)
  rw [ite_eq_right (Finsupp.single_ne_zero.2 (pow_ne_zero _ hp0)).symm, zero_add,
    Finset.sum_eq_single k₀ (fun k _ hk => Finset.sum_eq_zero fun j _ =>
      ite_eq_right fun h => hk ((single_pow_eq_single_pow_iff hp1).1 h).1)
      (fun h => absurd (Finset.mem_univ k₀) h),
    Finset.sum_eq_single j₀
      (fun j _ hj => ite_eq_right fun h => hj ((single_pow_eq_single_pow_iff hp1).1 h).2)
      (fun h => absurd (Finset.mem_range.2 hj₀) h), ite_eq_left rfl]

section Frobenius

variable [Fact p.Prime] [CharP κ p]

theorem pow_char_pow_sum (a₀ : κ) (a : Fin e → ℕ → κ) (N m : ℕ) :
    (C a₀ + ∑ k, ∑ j ∈ Finset.range N, C (a k j) * X k ^ p ^ j : MvPolynomial (Fin e) κ) ^ p ^ m =
      C (a₀ ^ p ^ m) + ∑ k, ∑ j ∈ Finset.range N, C (a k j ^ p ^ m) * X k ^ p ^ (j + m) := by
  simp only [add_pow_char_pow, sum_pow_char_pow, mul_pow, ← map_pow, ← pow_mul, ← pow_add]

theorem IsPAdditive.pow_char_pow {f : MvPolynomial (Fin e) κ} (hf : IsPAdditive p f) (m : ℕ) :
    IsPAdditive p (f ^ p ^ m) := by
  have hp1 := (Fact.out : p.Prime).one_lt
  rw [hf.eq_sum hp1 (Nat.lt_pow_self hp1), pow_char_pow_sum]
  exact (isPAdditive_C _).add
    (IsPAdditive.sum _ fun k _ => IsPAdditive.sum _ fun j _ => isPAdditive_C_mul_X_pow _ _ _)

/-- **CA1-4.** Affine `p`-additive tuples are closed under substitution. -/
theorem IsPAdditive.bind₁ {r : Fin e → MvPolynomial (Fin e) κ} (hr : ∀ l, IsPAdditive p (r l))
    {s : MvPolynomial (Fin e) κ} (hs : IsPAdditive p s) :
    IsPAdditive p (MvPolynomial.bind₁ r s) := by
  have hp1 := (Fact.out : p.Prime).one_lt
  rw [hs.eq_sum hp1 (Nat.lt_pow_self hp1)]
  simp only [map_add, map_sum, map_mul, bind₁_C_right, map_pow, bind₁_X_right]
  exact (isPAdditive_C _).add (IsPAdditive.sum _ fun l _ => IsPAdditive.sum _ fun m _ =>
    ((hr l).pow_char_pow m).C_mul _)

theorem IsPAdditive.coeff_pow_char_pow {f : MvPolynomial (Fin e) κ} (hf : IsPAdditive p f)
    {N : ℕ} (hN : f.totalDegree < p ^ N) (m n : ℕ) (k : Fin e) :
    (f ^ p ^ m).coeff (Finsupp.single k (p ^ n)) = ∑ j ∈ Finset.range N,
      if j + m = n then f.coeff (Finsupp.single k (p ^ j)) ^ p ^ m else 0 := by
  have hp1 := (Fact.out : p.Prime).one_lt
  conv_lhs => rw [hf.eq_sum hp1 hN, pow_char_pow_sum]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C, coeff_sum, coeff_C_mul,
    coeff_X_pow, single_pow_eq_single_pow_iff hp1, mul_ite, mul_one, mul_zero]
  rw [ite_eq_right (Finsupp.single_ne_zero.2 (pow_ne_zero _ (by omega))).symm, zero_add,
    Finset.sum_eq_single k
      (fun k' _ hk' => Finset.sum_eq_zero fun j _ => ite_eq_right fun h => hk' h.1)
      (fun h => absurd (Finset.mem_univ k) h)]
  simp only [true_and]

/-- The coefficient of `u_k^{p^n}` in a substitution of affine `p`-additive polynomials. -/
theorem coeff_bind₁_single {r : Fin e → MvPolynomial (Fin e) κ} (hr : ∀ l, IsPAdditive p (r l))
    {s : MvPolynomial (Fin e) κ} (hs : IsPAdditive p s) {N : ℕ}
    (hrN : ∀ l, (r l).totalDegree < p ^ N) (hsN : s.totalDegree < p ^ N) (k : Fin e) (n : ℕ) :
    (MvPolynomial.bind₁ r s).coeff (Finsupp.single k (p ^ n)) =
      ∑ l, ∑ m ∈ Finset.range N, ∑ j ∈ Finset.range N, if j + m = n then
        s.coeff (Finsupp.single l (p ^ m)) * (r l).coeff (Finsupp.single k (p ^ j)) ^ p ^ m
        else 0 := by
  have hp1 := (Fact.out : p.Prime).one_lt
  conv_lhs => rw [hs.eq_sum hp1 hsN]
  simp only [map_add, map_sum, map_mul, bind₁_C_right, map_pow, bind₁_X_right,
    AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C, coeff_sum, coeff_C_mul]
  rw [ite_eq_right (Finsupp.single_ne_zero.2 (pow_ne_zero _ (by omega))).symm, zero_add]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
  rw [(hr l).coeff_pow_char_pow (hrN l), Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [mul_ite, mul_zero]

end Frobenius

theorem sum_antidiagonal_ite_eq {M : Type*} [AddCommMonoid M] (N n : ℕ) (F : ℕ → ℕ → M) :
    ∑ x ∈ Finset.antidiagonal n, (if x.1 < N ∧ x.2 < N then F x.1 x.2 else 0) =
      ∑ m ∈ Finset.range N, ∑ j ∈ Finset.range N, if j + m = n then F m j else 0 := by
  rw [← Finset.sum_product', ← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext x
  simp only [Finset.mem_filter, Finset.mem_antidiagonal, Finset.mem_product, Finset.mem_range]
  constructor <;> intro h <;> omega

/-- **CA1-2.** The column matrix of a tuple of reduced linearizations, with `τ`-degrees below `N`:
entry `(i, k)` is `Σ_{j < N} coeff (single k (p ^ j)) (r i) τ^j`. -/
noncomputable def colMatrix (p N : ℕ) (r : Fin e → MvPolynomial (Fin e) κ) :
    Matrix (Fin e) (Fin e) (SkewPolynomial κ) :=
  Matrix.of fun i k => ∑ j ∈ Finset.range N,
    SkewPolynomial.monomial j ((r i).coeff (Finsupp.single k (p ^ j)))

/-- **CA1-3.** The coefficients of the column matrix; by `matCoords_coord` they are its
coordinates. -/
theorem coeff_colMatrix (N : ℕ) (r : Fin e → MvPolynomial (Fin e) κ) (i k : Fin e) (j : ℕ) :
    (colMatrix p N r i k).coeff j =
      if j < N then (r i).coeff (Finsupp.single k (p ^ j)) else 0 := by
  simp [colMatrix, skewCoeff_finset_sum, SkewPolynomial.coeff_monomial]

/-- **CA1-5.** Substitution of affine `p`-additive tuples is the product of column matrices, outer
map on the left. `N` bounds the `p`-degrees of `r`, `s` and the composite. -/
theorem colMatrix_bind₁ [MulSemiringAction (Multiplicative ℕ) κ] [Fact p.Prime] [CharP κ p]
    (hp : ∀ a : κ, (Multiplicative.ofAdd 1 : Multiplicative ℕ) • a = a ^ p) {N : ℕ}
    {r s : Fin e → MvPolynomial (Fin e) κ} (hr : ∀ l, IsPAdditive p (r l))
    (hs : ∀ i, IsPAdditive p (s i)) (hrN : ∀ l, (r l).totalDegree < p ^ N)
    (hsN : ∀ i, (s i).totalDegree < p ^ N)
    (hN : ∀ i, (MvPolynomial.bind₁ r (s i)).totalDegree < p ^ N) :
    colMatrix p N (fun i => MvPolynomial.bind₁ r (s i)) = colMatrix p N s * colMatrix p N r := by
  have hp1 := (Fact.out : p.Prime).one_lt
  have hp0 : p ≠ 0 := by omega
  refine Matrix.ext fun i k => SkewPolynomial.ext fun n => ?_
  simp only [Matrix.mul_apply, skewCoeff_finset_sum, SkewDegree.coeff_mul, coeff_colMatrix,
    iterate_φ_eq_pow hp]
  rw [coeff_bind₁_single hr (hs i) hrN (hsN i) k n]
  have key : ∀ l, ∑ x ∈ Finset.antidiagonal n,
      (if x.1 < N then (s i).coeff (Finsupp.single l (p ^ x.1)) else 0) *
        (if x.2 < N then (r l).coeff (Finsupp.single k (p ^ x.2)) else 0) ^ p ^ x.1 =
      ∑ m ∈ Finset.range N, ∑ j ∈ Finset.range N, if j + m = n then
        (s i).coeff (Finsupp.single l (p ^ m)) * (r l).coeff (Finsupp.single k (p ^ j)) ^ p ^ m
        else 0 := by
    intro l
    rw [← sum_antidiagonal_ite_eq]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h1 : x.1 < N <;> by_cases h2 : x.2 < N <;> simp [h1, h2, hp0]
  simp only [key]
  split_ifs with hn
  · rfl
  · rw [← coeff_bind₁_single hr (hs i) hrN (hsN i) k n]
    by_contra hc
    have h := le_totalDegree (mem_support_iff.2 (Ne.symm hc))
    rw [Finsupp.sum_single_index rfl] at h
    exact (h.trans_lt (hN i)).not_ge (Nat.pow_le_pow_right (by omega) (not_lt.1 hn))

/-- **CA1-6.** The character twist of a tuple: `(twist χ s)_i (u) = χ_i · s_i (χ⁻¹ u)`. -/
noncomputable def twist (χ : Fin e → κˣ) (s : Fin e → MvPolynomial (Fin e) κ) :
    Fin e → MvPolynomial (Fin e) κ :=
  fun i => C (χ i : κ) * MvPolynomial.bind₁ (fun k => C (↑(χ k)⁻¹ : κ) * X k) (s i)

theorem bind₁_scale_monomial (c : Fin e → κ) (d : Fin e →₀ ℕ) (a : κ) :
    MvPolynomial.bind₁ (fun k => C (c k) * X k) (monomial d a) =
      monomial d (a * d.prod fun k n => c k ^ n) := by
  rw [bind₁_monomial, monomial_eq, Finsupp.prod, Finsupp.prod]
  simp only [mul_pow, Finset.prod_mul_distrib, map_mul, map_prod, map_pow]
  ring

theorem coeff_bind₁_scale (c : Fin e → κ) (f : MvPolynomial (Fin e) κ) (m : Fin e →₀ ℕ) :
    (MvPolynomial.bind₁ (fun k => C (c k) * X k) f).coeff m =
      (m.prod fun k n => c k ^ n) * f.coeff m := by
  induction f using MvPolynomial.induction_on' with
  | monomial u a =>
    rw [bind₁_scale_monomial, coeff_monomial, coeff_monomial]
    split_ifs with h
    · subst h
      ring
    · rw [mul_zero]
  | add f g hf hg =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hf, hg, mul_add]

theorem coeff_twist (χ : Fin e → κˣ) (s : Fin e → MvPolynomial (Fin e) κ) (i : Fin e)
    (m : Fin e →₀ ℕ) :
    (twist χ s i).coeff m = χ i * (m.prod fun k n => (↑(χ k)⁻¹ : κ) ^ n) * (s i).coeff m := by
  rw [twist, coeff_C_mul, coeff_bind₁_scale, mul_assoc]

theorem IsPAdditive.twist (χ : Fin e → κˣ) {s : Fin e → MvPolynomial (Fin e) κ}
    (hs : ∀ i, IsPAdditive p (s i)) (i : Fin e) : IsPAdditive p (AbsorbingWord.twist χ s i) :=
  IsPAdditive.of_coeff fun m hm =>
    hs i m (mem_support_iff.2 (right_ne_zero_of_mul (by rwa [coeff_twist] at hm)))

theorem totalDegree_twist_le (χ : Fin e → κˣ) (s : Fin e → MvPolynomial (Fin e) κ) (i : Fin e) :
    (twist χ s i).totalDegree ≤ (s i).totalDegree :=
  totalDegree_le_of_support_subset fun m hm => mem_support_iff.2
    (right_ne_zero_of_mul (by rwa [mem_support_iff, coeff_twist] at hm))

section Diag

variable [MulSemiringAction (Multiplicative ℕ) κ]

/-- **CA1-7.** The diagonal unit of a character tuple in `Mat_e(κ{τ})`. -/
noncomputable def diagUnit (χ : Fin e → κˣ) : (Matrix (Fin e) (Fin e) (SkewPolynomial κ))ˣ where
  val := Matrix.diagonal fun i => SkewPolynomial.C (χ i : κ)
  inv := Matrix.diagonal fun i => SkewPolynomial.C (↑(χ i)⁻¹ : κ)
  val_inv := by simp [Matrix.diagonal_mul_diagonal, ← SkewPolynomial.C_mul, SkewPolynomial.C_1]
  inv_val := by simp [Matrix.diagonal_mul_diagonal, ← SkewPolynomial.C_mul, SkewPolynomial.C_1]

/-- **CA1-8.** The twist is conjugation by the diagonal unit:
`colMatrix (twist χ s) = D_χ * colMatrix s * D_χ⁻¹`. -/
theorem colMatrix_twist (hp : ∀ a : κ, (Multiplicative.ofAdd 1 : Multiplicative ℕ) • a = a ^ p)
    (N : ℕ) (χ : Fin e → κˣ) (s : Fin e → MvPolynomial (Fin e) κ) :
    colMatrix p N (twist χ s) = (diagUnit χ : Matrix (Fin e) (Fin e) (SkewPolynomial κ)) *
      colMatrix p N s * ((diagUnit χ)⁻¹ : (Matrix (Fin e) (Fin e) (SkewPolynomial κ))ˣ) := by
  refine Matrix.ext fun i k => ?_
  change _ = (Matrix.diagonal _ * _ * Matrix.diagonal fun i => SkewPolynomial.C (↑(χ i)⁻¹ : κ) :
    Matrix (Fin e) (Fin e) (SkewPolynomial κ)) i k
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [colMatrix, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul,
    SkewPolynomial.C_mul_monomial, SkewPolynomial.monomial_mul_C, iterate_φ_eq_pow hp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_twist, Finsupp.prod_single_index (by simp)]
  congr 1
  ring

end Diag

end Singularity.Charts.AbsorbingWord
