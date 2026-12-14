/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.Additive.Elementary

/-!
# Twisted combinations of characters and invertible leading matrices

Statement C, issue #1435 (R1 block B3.3). A character on pairs of vectors has a left block and a
right block. Given rows `ψ l` of degrees at most `D l`, constants `c` and a degree `d`, the twisted
combination composes row `l` with `X ^ p ^ (d - D l)` and scales it by `c l ^ p ^ d`; its
coefficient in degree `d` is the `p ^ d`-th power of the combination of the top coefficients.

Among the systems of rows in a set of characters whose left top coefficients form an invertible
matrix, one with the least total degree reduces every character in the set by twisted
combinations. If the left and right blocks of every character vanishing on `Z` have the same
degree bound, the right top coefficients of such a system are invertible too, and its rows cut
out the common zero locus of all characters vanishing on `Z`.

* `charDegreeLT`, `mem_charDegreeLT`: characters of degree below `d`.
* `twistedComb`, `coeff_twistedComb`, `twistedComb_mem_charDegreeLT`, `coeff_twistedComb_self`
  and `twistedComb_mem_charAnnihilator`: twisted combinations.
* `IsLeadingSystem`, `exists_isLeadingSystem_min` and `exists_coeff_eq_pow_sum`: systems of
  least total degree.
* `det_ne_zero_of_isLeadingSystem` and `characterEval_eq_zero_of_isLeadingSystem`: the right top
  coefficients and the zero locus.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

namespace Singularity.Charts.Letter

open Set Polynomial

universe v w w'

section Degree

variable {κ : Type v} [Field κ]

/-- The characters on `ι` all of whose coordinates have degree below `d`. -/
noncomputable def charDegreeLT (ι : Type w) (d : ℕ) : Submodule κ (ι → κ[X]) :=
  Submodule.pi univ fun _ => degreeLT κ d

theorem mem_charDegreeLT {ι : Type w} {d : ℕ} {χ : ι → κ[X]} :
    χ ∈ charDegreeLT ι d ↔ ∀ i k, d ≤ k → (χ i).coeff k = 0 := by
  simp [charDegreeLT, Submodule.mem_pi, mem_degreeLT, degree_lt_iff_coeff_zero]

theorem natDegree_le_of_mem_charDegreeLT {ι : Type w} {d : ℕ} {χ : ι → κ[X]}
    (h : χ ∈ charDegreeLT ι (d + 1)) (i : ι) : (χ i).natDegree ≤ d :=
  natDegree_le_iff_coeff_eq_zero.2 fun k hk => mem_charDegreeLT.1 h i k hk

theorem mem_charDegreeLT_of_coeff_eq_zero {ι : Type w} {d : ℕ} {χ : ι → κ[X]}
    (h : χ ∈ charDegreeLT ι (d + 1)) (h' : ∀ i, (χ i).coeff d = 0) : χ ∈ charDegreeLT ι d :=
  mem_charDegreeLT.2 fun i k hk => hk.eq_or_lt.elim (fun e => e ▸ h' i)
    fun hk => mem_charDegreeLT.1 h i k hk

theorem mem_charDegreeLT_of_natDegree_le {ι : Type w} {d : ℕ} {χ : ι → κ[X]}
    (h : ∀ i, (χ i).natDegree ≤ d) : χ ∈ charDegreeLT ι (d + 1) :=
  mem_charDegreeLT.2 fun i _ hk => coeff_eq_zero_of_natDegree_lt ((h i).trans_lt hk)

end Degree

section Twisted

variable {κ : Type v} [Field κ] (p : ℕ) [Fact p.Prime] [CharP κ p] {ι : Type w} {σ : Type w'}
  [Fintype σ]

/-- The twisted combination of rows `ψ l` of degrees `D l` with constants `c` in degree `d`: the sum
of the rows composed with `X ^ p ^ (d - D l)` and scaled by `c l ^ p ^ d`. -/
noncomputable def twistedComb (ψ : σ → ι → κ[X]) (D : σ → ℕ) (c : σ → κ) (d : ℕ) :
    ι → κ[X] :=
  ∑ l, c l ^ p ^ d • fun i => additiveComp p (monomial (d - D l) 1) (ψ l i)

variable {ψ : σ → ι → κ[X]} {D : σ → ℕ} {c : σ → κ} {d : ℕ}

omit [CharP κ p] in
theorem coeff_twistedComb (hc : ∀ l, d < D l → c l = 0) (i : ι) (k : ℕ) :
    (twistedComb p ψ D c d i).coeff (d + k) =
      ∑ l, c l ^ p ^ d * (ψ l i).coeff (D l + k) ^ p ^ (d - D l) := by
  simp only [twistedComb, Finset.sum_apply, Pi.smul_apply, finsetSum_coeff, coeff_smul,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rcases le_or_gt (D l) d with hl | hl
  · rw [show d + k = d - D l + (D l + k) by omega, coeff_additiveComp_monomial_one]
  · simp [hc l hl, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]

omit [CharP κ p] in
theorem twistedComb_mem_charDegreeLT (hc : ∀ l, d < D l → c l = 0)
    (hD : ∀ l i, (ψ l i).natDegree ≤ D l) : twistedComb p ψ D c d ∈ charDegreeLT ι (d + 1) := by
  refine mem_charDegreeLT.2 fun i k hk => ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [add_assoc, coeff_twistedComb p hc]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [coeff_eq_zero_of_natDegree_lt (by have := hD l i; omega),
    zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), mul_zero]

theorem coeff_twistedComb_self (hc : ∀ l, d < D l → c l = 0) (i : ι) {a : σ → κ}
    (ha : ∀ l, (ψ l i).coeff (D l) = a l ^ p ^ D l) :
    (twistedComb p ψ D c d i).coeff d = (∑ l, c l * a l) ^ p ^ d := by
  have h := coeff_twistedComb p (ψ := ψ) hc i 0
  rw [add_zero] at h
  rw [h, sum_pow_char_pow]
  refine Finset.sum_congr rfl fun l _ => ?_
  rcases le_or_gt (D l) d with hl | hl
  · rw [add_zero, ha, ← pow_mul, ← pow_add, Nat.add_sub_cancel' hl, mul_pow]
  · simp [hc l hl, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]

theorem twistedComb_mem_charAnnihilator [Fintype ι] {Z : Set (ι → κ)}
    (hψ : ∀ l, ψ l ∈ charAnnihilator p Z) (c : σ → κ) (d : ℕ) :
    twistedComb p ψ D c d ∈ charAnnihilator p Z :=
  Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ fun z hz => by
    rw [characterEval_pow_frobenius, hψ l z hz,
      zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]

end Twisted

section Leading

variable {κ : Type v} [Field κ] (p : ℕ) {σ : Type w} [Fintype σ] [DecidableEq σ]

/-- Rows `ψ l` with the property `P` and of degrees at most `D l`, whose left blocks have top
coefficients `a l i ^ p ^ D l` for a matrix `a` of nonzero determinant. -/
def IsLeadingSystem (P : (σ ⊕ σ → κ[X]) → Prop) (ψ : σ → σ ⊕ σ → κ[X]) (D : σ → ℕ)
    (a : Matrix σ σ κ) : Prop :=
  (∀ l, P (ψ l)) ∧ a.det ≠ 0 ∧ (∀ l i, (ψ l i).natDegree ≤ D l) ∧
    ∀ l i, (ψ l (Sum.inl i)).coeff (D l) = a l i ^ p ^ D l

variable [IsAlgClosed κ] [Fact p.Prime]

omit [Fintype σ] [DecidableEq σ] in
theorem exists_pow_pow_eq (d : ℕ) (x : κ) : ∃ y : κ, y ^ p ^ d = x :=
  IsAlgClosed.exists_pow_nat_eq x (pow_pos (Fact.out : p.Prime).pos d)

/-- If every row of the property `P` with one nonzero left coordinate exists, there is a leading
system of the least total degree. -/
theorem exists_isLeadingSystem_min {P : (σ ⊕ σ → κ[X]) → Prop}
    (hP : ∀ i, ∃ χ, P χ ∧ χ (Sum.inl i) ≠ 0 ∧ (∀ j, j ≠ i → χ (Sum.inl j) = 0) ∧
      ∀ j, (χ (Sum.inr j)).natDegree ≤ (χ (Sum.inl i)).natDegree) :
    ∃ ψ D a, IsLeadingSystem p P ψ D a ∧
      ∀ ψ' D' a', IsLeadingSystem p P ψ' D' a' → ∑ l, D l ≤ ∑ l, D' l := by
  have hex : ∃ n ψ D a, IsLeadingSystem p P ψ D a ∧ ∑ l, D l = n := by
    choose χ hχ h0 hz hr using hP
    choose w hw using fun i => exists_pow_pow_eq p (χ i (Sum.inl i)).natDegree
      (χ i (Sum.inl i)).leadingCoeff
    refine ⟨_, χ, fun i => (χ i (Sum.inl i)).natDegree, Matrix.diagonal w,
      ⟨hχ, ?_, fun l => ?_, fun l i => ?_⟩, rfl⟩
    · rw [Matrix.det_diagonal]
      refine Finset.prod_ne_zero_iff.2 fun i _ e => h0 i (leadingCoeff_eq_zero.1 ?_)
      rw [← hw i, e, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
    · rintro (i | i)
      · by_cases e : i = l
        · rw [e]
        · simp [hz l i e]
      · exact hr l i
    · by_cases e : i = l
      · rw [e, Matrix.diagonal_apply_eq, hw]; rfl
      · rw [hz l i e, Matrix.diagonal_apply_ne' _ e,
          zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), coeff_zero]
  classical
  obtain ⟨ψ, D, a, h, hn⟩ := Nat.find_spec hex
  exact ⟨ψ, D, a, h, fun ψ' D' a' h' => hn ▸ Nat.find_min' hex ⟨ψ', D', a', h', rfl⟩⟩

/-- For a leading system of the least total degree, the left coefficients in degree `d` of a row of
the property `P` and of degree at most `d` are the `p ^ d`-th powers of a combination of the rows
of `a` with constants vanishing on the rows of degree above `d`. -/
theorem exists_coeff_eq_pow_sum {P : (σ ⊕ σ → κ[X]) → Prop} {ψ : σ → σ ⊕ σ → κ[X]} {D : σ → ℕ}
    {a : Matrix σ σ κ} (h : IsLeadingSystem p P ψ D a)
    (hmin : ∀ ψ' D' a', IsLeadingSystem p P ψ' D' a' → ∑ l, D l ≤ ∑ l, D' l)
    {χ : σ ⊕ σ → κ[X]} (hχ : P χ) {d : ℕ} (hd : χ ∈ charDegreeLT (σ ⊕ σ) (d + 1)) :
    ∃ c : σ → κ, (∀ l, d < D l → c l = 0) ∧
      ∀ i, (χ (Sum.inl i)).coeff d = (∑ l, c l * a l i) ^ p ^ d := by
  choose w hw using fun i => exists_pow_pow_eq p d ((χ (Sum.inl i)).coeff d)
  have ha : IsUnit a.det := isUnit_iff_ne_zero.2 h.2.1
  set c : σ → κ := Matrix.vecMul w a⁻¹ with hcdef
  have hc : ∀ i, ∑ l, c l * a l i = w i := fun i => by
    have := congrFun (show Matrix.vecMul c a = w by
      rw [hcdef, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ ha, Matrix.vecMul_one]) i
    simpa [Matrix.vecMul, dotProduct] using this
  refine ⟨c, fun l hl => ?_, fun i => by rw [hc, hw]⟩
  by_contra hcl
  have hrow : (∑ m, c m • a m) = w := funext fun i => by simp [Finset.sum_apply, hc]
  have h' : IsLeadingSystem p P (Function.update ψ l χ) (Function.update D l d)
      (a.updateRow l w) := by
    refine ⟨fun m => ?_, ?_, fun m i => ?_, fun m i => ?_⟩
    · by_cases e : m = l
      · rw [e, Function.update_self]; exact hχ
      · rw [Function.update_of_ne e]; exact h.1 m
    · rw [← hrow, Matrix.det_updateRow_sum, smul_eq_mul]
      exact mul_ne_zero hcl h.2.1
    · by_cases e : m = l
      · rw [e, Function.update_self, Function.update_self]
        exact natDegree_le_of_mem_charDegreeLT hd i
      · rw [Function.update_of_ne e, Function.update_of_ne e]; exact h.2.2.1 m i
    · by_cases e : m = l
      · rw [e, Function.update_self, Function.update_self, Matrix.updateRow_self, hw]
      · rw [Function.update_of_ne e, Function.update_of_ne e, Matrix.updateRow_ne e]
        exact h.2.2.2 m i
  refine (hmin _ _ _ h').not_gt (Finset.sum_lt_sum (fun m _ => ?_) ⟨l, Finset.mem_univ _, ?_⟩)
  · by_cases e : m = l
    · rw [e, Function.update_self]; exact hl.le
    · rw [Function.update_of_ne e]
  · rw [Function.update_self]; exact hl

variable [CharP κ p]

omit [IsAlgClosed κ] in
/-- If the left and right blocks of every character vanishing on `Z` have the same degree bounds,
the right top coefficients of a leading system of the least total degree in the characters
vanishing on `Z` form a matrix of nonzero determinant. -/
theorem det_ne_zero_of_isLeadingSystem {Z : Set (σ ⊕ σ → κ)} {Q : (σ ⊕ σ → κ[X]) → Prop}
    (h1 : ∀ χ ∈ charAnnihilator p Z, ∀ d, (fun i => χ (Sum.inl i)) ∈ charDegreeLT σ d ↔
      (fun i => χ (Sum.inr i)) ∈ charDegreeLT σ d)
    {ψ : σ → σ ⊕ σ → κ[X]} {D : σ → ℕ} {a b : Matrix σ σ κ}
    (h : IsLeadingSystem p (fun φ => φ ∈ charAnnihilator p Z ∧ Q φ) ψ D a)
    (hb : ∀ l i, (ψ l (Sum.inr i)).coeff (D l) = b l i ^ p ^ D l) : b.det ≠ 0 := by
  intro hb0
  obtain ⟨c, hc0, hcb⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hb0
  set d := Finset.univ.sup D
  have hcd : ∀ l, d < D l → c l = 0 := fun l hl =>
    absurd (Finset.le_sup (f := D) (Finset.mem_univ l)) hl.not_ge
  have hmem := twistedComb_mem_charAnnihilator p (D := D) (fun l => (h.1 l).1) c d
  have hdeg := twistedComb_mem_charDegreeLT p hcd h.2.2.1
  have hr : (fun i => twistedComb p ψ D c d (Sum.inr i)) ∈ charDegreeLT σ d :=
    mem_charDegreeLT_of_coeff_eq_zero (mem_charDegreeLT.2 fun i k hk =>
      mem_charDegreeLT.1 hdeg (Sum.inr i) k hk) fun i => by
      rw [coeff_twistedComb_self p hcd _ fun l => hb l i]
      have := congrFun hcb i
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at this
      rw [this, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
  have hl := (h1 _ hmem d).2 hr
  have hca : Matrix.vecMul c a = 0 := funext fun i => by
    have := mem_charDegreeLT.1 hl i d le_rfl
    rw [coeff_twistedComb_self p hcd _ fun l => h.2.2.2 l i] at this
    simpa [Matrix.vecMul, dotProduct] using pow_eq_zero_iff (pow_ne_zero _
      (Fact.out : p.Prime).ne_zero) |>.1 this
  exact h.2.1 (Matrix.exists_vecMul_eq_zero_iff.1 ⟨c, hc0, hca⟩)

/-- Under the same degree bounds, if every character vanishing on `Z` of degree below `d` is a
combination of characters vanishing on `Z` with the property `Q` and degree below `d`, the rows of
a leading system of the least total degree cut out the zero locus of all characters vanishing on
`Z`. -/
theorem characterEval_eq_zero_of_isLeadingSystem {Z : Set (σ ⊕ σ → κ)}
    {Q : (σ ⊕ σ → κ[X]) → Prop}
    (h1 : ∀ χ ∈ charAnnihilator p Z, ∀ d, (fun i => χ (Sum.inl i)) ∈ charDegreeLT σ d ↔
      (fun i => χ (Sum.inr i)) ∈ charDegreeLT σ d)
    (h2 : ∀ χ ∈ charAnnihilator p Z, ∀ d, χ ∈ charDegreeLT (σ ⊕ σ) d →
      χ ∈ Submodule.span κ {φ | (φ ∈ charAnnihilator p Z ∧ Q φ) ∧
        φ ∈ charDegreeLT (σ ⊕ σ) d})
    {ψ : σ → σ ⊕ σ → κ[X]} {D : σ → ℕ} {a : Matrix σ σ κ}
    (h : IsLeadingSystem p (fun φ => φ ∈ charAnnihilator p Z ∧ Q φ) ψ D a)
    (hmin : ∀ ψ' D' a', IsLeadingSystem p (fun φ => φ ∈ charAnnihilator p Z ∧ Q φ) ψ' D' a' →
      ∑ l, D l ≤ ∑ l, D' l)
    (z : σ ⊕ σ → κ) (hz : ∀ l, characterEval p (ψ l) z = 0) :
    ∀ χ ∈ charAnnihilator p Z, characterEval p χ z = 0 := by
  have hψz : ∀ c d, twistedComb p ψ D c d ∈ charAnnihilator p {z} := fun c d =>
    twistedComb_mem_charAnnihilator p (fun l => by simpa using hz l) c d
  suffices H : ∀ d, ∀ χ ∈ charAnnihilator p Z, χ ∈ charDegreeLT (σ ⊕ σ) d →
      χ ∈ charAnnihilator p {z} by
    intro χ hχ
    exact H _ χ hχ (mem_charDegreeLT_of_natDegree_le fun i =>
      Finset.le_sup (f := fun i => (χ i).natDegree) (Finset.mem_univ i)) z rfl
  intro d
  induction d with
  | zero =>
    intro χ _ h0
    have : χ = 0 := funext fun i => Polynomial.ext fun k =>
      mem_charDegreeLT.1 h0 i k (Nat.zero_le _)
    rw [this]; exact zero_mem _
  | succ d ih =>
    intro χ hχ hd
    refine Submodule.span_le.2 ?_ (h2 χ hχ _ hd)
    rintro φ ⟨hφ, hφd⟩
    obtain ⟨c, hc0, hc⟩ := exists_coeff_eq_pow_sum p h hmin hφ hφd
    have hm := sub_mem hφ.1 (twistedComb_mem_charAnnihilator p (D := D) (fun l => (h.1 l).1) c d)
    have hdeg := sub_mem hφd (twistedComb_mem_charDegreeLT p hc0 h.2.2.1)
    have hl : (fun i => (φ - twistedComb p ψ D c d) (Sum.inl i)) ∈ charDegreeLT σ d :=
      mem_charDegreeLT_of_coeff_eq_zero (mem_charDegreeLT.2 fun i k hk =>
        mem_charDegreeLT.1 hdeg (Sum.inl i) k hk) fun i => by
        rw [Pi.sub_apply, coeff_sub, hc, coeff_twistedComb_self p hc0 _ fun l => h.2.2.2 l i,
          sub_self]
    have hr := (h1 _ hm d).1 hl
    have := ih _ hm (mem_charDegreeLT.2 fun i k hk => by
      rcases i with i | i
      · exact mem_charDegreeLT.1 hl i k hk
      · exact mem_charDegreeLT.1 hr i k hk)
    simpa using add_mem this (hψz c d)

end Leading

end Singularity.Charts.Letter
