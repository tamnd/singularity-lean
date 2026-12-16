/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Defs
import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Residues and values in a real valued field

For the extension of isometric embeddings into a large valued field `P` (item F13 of the plan for Statement F), this file collects what is used about the residue field and the value group of a rank one valuation `v : P → ℝ≥0`. It is the abstract form of the facts about `κ((t^ℝ))` in `Singularity/Charts/LargeClosure.lean`.

## Main definitions

* `Singularity.LargeField.ResidueField v`: the residue field of the valuation ring of `v`.
* `Singularity.LargeField.res v x`: the residue of `x`, set to `0` when `v x > 1`.
* `Singularity.LargeField.resSubfield v S`: the residues of the elements of `S` of absolute value at most `1`, a subfield of the residue field.

## Main results

* `Singularity.LargeField.res_eq_res_iff`: two elements of absolute value at most `1` have the same residue if and only if their difference has absolute value less than `1`.
* `Singularity.LargeField.isAlgClosed_residueField`: the residue field of an algebraically closed valued field is algebraically closed.
* `Singularity.LargeField.mem_resSubfield_of_isAlgebraic`: the residue field of an algebraically closed subfield `S` is algebraically closed in the residue field of `P`.
* `Singularity.LargeField.exists_valuation_eq_of_span`: an algebraically closed subfield `S` whose values have logarithms spanning `ℝ` over `ℚ` has all values of `P`.

## The choices

The residue map is a total function `P → ResidueField v`, so that it can be applied to any element and the hypothesis `v x ≤ 1` appears only in the lemmas. The value group is handled through the logarithms `Real.log (v x)`, a `ℚ`-subspace of `ℝ` when the subfield is algebraically closed.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Polynomial IsLocalRing

namespace Singularity.LargeField

variable {P : Type*} [Field P] (v : Valuation P ℝ≥0)

/-- The residue field of the valuation ring of `v`. -/
abbrev ResidueField : Type _ := IsLocalRing.ResidueField v.valuationSubring

/-- The residue of `x`, and `0` when `v x > 1`. -/
noncomputable def res (x : P) : ResidueField v :=
  if h : v x ≤ 1 then residue v.valuationSubring ⟨x, h⟩ else 0

variable {v}

theorem res_of_le_one {x : P} (h : v x ≤ 1) :
    res v x = residue v.valuationSubring ⟨x, h⟩ := by
  simp [res, h]

theorem res_coe (a : v.valuationSubring) : res v a = residue v.valuationSubring a :=
  res_of_le_one a.2

theorem res_add {x y : P} (hx : v x ≤ 1) (hy : v y ≤ 1) : res v (x + y) = res v x + res v y := by
  rw [res_of_le_one hx, res_of_le_one hy, ← map_add]
  exact res_coe ((⟨x, hx⟩ : v.valuationSubring) + ⟨y, hy⟩)

theorem res_mul {x y : P} (hx : v x ≤ 1) (hy : v y ≤ 1) : res v (x * y) = res v x * res v y := by
  rw [res_of_le_one hx, res_of_le_one hy, ← map_mul]
  exact res_coe ((⟨x, hx⟩ : v.valuationSubring) * ⟨y, hy⟩)

theorem res_neg {x : P} (hx : v x ≤ 1) : res v (-x) = -res v x := by
  rw [res_of_le_one hx, ← map_neg]
  exact res_coe (-(⟨x, hx⟩ : v.valuationSubring))

theorem res_sub {x y : P} (hx : v x ≤ 1) (hy : v y ≤ 1) : res v (x - y) = res v x - res v y := by
  rw [res_of_le_one hx, res_of_le_one hy, ← map_sub]
  exact res_coe ((⟨x, hx⟩ : v.valuationSubring) - ⟨y, hy⟩)

@[simp] theorem res_one : res v (1 : P) = 1 := by
  rw [← map_one (residue v.valuationSubring)]
  exact res_coe 1

@[simp] theorem res_zero : res v (0 : P) = 0 := by
  rw [← map_zero (residue v.valuationSubring)]
  exact res_coe 0

/-- An element of absolute value at most `1` has residue `0` if and only if its absolute value is less than `1`. -/
theorem res_eq_zero_iff {x : P} (h : v x ≤ 1) : res v x = 0 ↔ v x < 1 := by
  rw [res_of_le_one h, residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff,
    ← v.isEquiv_valuation_valuationSubring.lt_one_iff_lt_one]

/-- Two elements of absolute value at most `1` have the same residue if and only if their difference has absolute value less than `1`. -/
theorem res_eq_res_iff {x y : P} (hx : v x ≤ 1) (hy : v y ≤ 1) :
    res v x = res v y ↔ v (x - y) < 1 := by
  rw [← res_eq_zero_iff ((v.map_sub x y).trans (max_le hx hy)), res_sub hx hy, sub_eq_zero]

/-- An element of absolute value at most `1` has nonzero residue if and only if its absolute value is `1`. -/
theorem res_ne_zero_iff {x : P} (h : v x ≤ 1) : res v x ≠ 0 ↔ v x = 1 := by
  rw [ne_eq, res_eq_zero_iff h, not_lt]
  exact ⟨fun h1 => le_antisymm h h1, fun h1 => h1.ge⟩

/-- Every element of the residue field is the residue of an element of absolute value at most `1`. -/
theorem exists_res_eq (c : ResidueField v) : ∃ x : P, v x ≤ 1 ∧ res v x = c := by
  obtain ⟨a, rfl⟩ := residue_surjective c
  exact ⟨a, a.2, res_coe a⟩

theorem res_sum {ι : Type*} (s : Finset ι) {f : ι → P} (hf : ∀ i ∈ s, v (f i) ≤ 1) :
    res v (∑ i ∈ s, f i) = ∑ i ∈ s, res v (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have hs : ∀ i ∈ s, v (f i) ≤ 1 := fun i hi => hf i (Finset.mem_cons_of_mem hi)
    rw [Finset.sum_cons, Finset.sum_cons, res_add (hf a (Finset.mem_cons_self a s))
      (Valuation.map_sum_le _ hs), ih hs]

theorem res_pow {x : P} (hx : v x ≤ 1) (n : ℕ) : res v (x ^ n) = res v x ^ n := by
  rw [res_of_le_one hx, ← map_pow]
  exact res_coe ((⟨x, hx⟩ : v.valuationSubring) ^ n)

/-- The residue of `y^n + ∑ b_i y^i` for `y` and `b_i` of absolute value at most `1`. -/
theorem res_monic_eval {n : ℕ} {b : Fin n → P} (hb : ∀ i, v (b i) ≤ 1) {y : P} (hy : v y ≤ 1) :
    res v (y ^ n + ∑ i : Fin n, b i * y ^ (i : ℕ)) =
      res v y ^ n + ∑ i : Fin n, res v (b i) * res v y ^ (i : ℕ) := by
  have hpow : ∀ m : ℕ, v (y ^ m) ≤ 1 := fun m => by
    rw [map_pow]
    exact pow_le_one₀ zero_le hy
  have hterm : ∀ i : Fin n, v (b i * y ^ (i : ℕ)) ≤ 1 := fun i => by
    rw [map_mul]
    exact mul_le_one' (hb i) (hpow i)
  rw [res_add (hpow n) ?_, res_pow hy, res_sum _ fun i _ => hterm i]
  · exact congrArg _ (Finset.sum_congr rfl fun i _ => by rw [res_mul (hb i) (hpow i), res_pow hy])
  · exact (Valuation.map_sum_le _ fun i _ => hterm i)

/-- A root `y` of `X^n + ∑ b_i X^i` with `v (b_i) ≤ 1` has `v y ≤ 1`. -/
theorem valuation_le_one_of_root {n : ℕ} {b : Fin n → P} (hb : ∀ i, v (b i) ≤ 1) {y : P}
    (hy : y ^ n + ∑ i : Fin n, b i * y ^ (i : ℕ) = 0) : v y ≤ 1 := by
  by_contra hlt
  rw [not_le] at hlt
  have hpos : v y ^ n ≠ 0 := pow_ne_zero _ (zero_lt_one.trans hlt).ne'
  have hsum : v (∑ i : Fin n, b i * y ^ (i : ℕ)) < v y ^ n := by
    refine Valuation.map_sum_lt _ hpos fun i _ => ?_
    rw [map_mul, map_pow]
    calc v (b i) * v y ^ (i : ℕ) ≤ 1 * v y ^ (i : ℕ) :=
          mul_le_mul_of_nonneg_right (hb i) zero_le
      _ = v y ^ (i : ℕ) := one_mul _
      _ < v y ^ n := pow_lt_pow_right₀ hlt i.2
  rw [eq_neg_of_add_eq_zero_right hy, Valuation.map_neg, map_pow] at hsum
  exact lt_irrefl _ hsum

/-- A monic polynomial `p` of degree `n` evaluates to `c^n + ∑_{i < n} p_i c^i`. -/
theorem eval_eq_of_monic {K : Type*} [Field K] {p : K[X]} (hp : p.Monic) (c : K) :
    p.eval c = c ^ p.natDegree + ∑ i : Fin p.natDegree, p.coeff i * c ^ (i : ℕ) := by
  conv_lhs => rw [hp.as_sum]
  simp only [eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C]
  exact congrArg (c ^ p.natDegree + ·)
    (Fin.sum_univ_eq_sum_range (fun i => p.coeff i * c ^ i) p.natDegree).symm

/-- The residue field of an algebraically closed valued field is algebraically closed: a monic polynomial over the residue field lifts to a monic polynomial with coefficients of absolute value at most `1`, whose roots have absolute value at most `1`, and the residue of a root is a root. -/
theorem isAlgClosed_residueField [IsAlgClosed P] : IsAlgClosed (ResidueField v) := by
  refine IsAlgClosed.of_exists_root _ fun p hp hirr => ?_
  set n := p.natDegree
  have hn : n ≠ 0 := (Polynomial.natDegree_pos_iff_degree_pos.2
    (Polynomial.degree_pos_of_irreducible hirr)).ne'
  choose b hb1 hbr using fun i : Fin n => exists_res_eq (p.coeff i)
  let Q : P[X] := X ^ n + ∑ i : Fin n, C (b i) * X ^ (i : ℕ)
  have hQm : Q.Monic := monic_X_pow_add (degree_sum_fin_lt _)
  have hQd : Q.degree ≠ 0 := by
    rw [degree_add_eq_left_of_degree_lt ((degree_sum_fin_lt _).trans_eq (degree_X_pow n).symm),
      degree_X_pow]
    exact_mod_cast hn
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root Q hQd
  have hQy : y ^ n + ∑ i : Fin n, b i * y ^ (i : ℕ) = 0 := by
    simpa [Q, eval_finsetSum] using hy
  have hy1 := valuation_le_one_of_root hb1 hQy
  refine ⟨res v y, ?_⟩
  rw [eval_eq_of_monic hp]
  have h := congrArg (res v) hQy
  rw [res_monic_eval hb1 hy1, res_zero] at h
  simpa only [hbr] using h

section Subfield

/-- The residue field of a subfield `S` of `P`: the residues of the elements `e ∈ S` with `v e ≤ 1`, a subfield of the residue field of `v`. -/
def resSubfield (v : Valuation P ℝ≥0) (S : Subfield P) : Subfield (ResidueField v) where
  carrier := {c | ∃ e ∈ S, v e ≤ 1 ∧ res v e = c}
  mul_mem' := by
    rintro _ _ ⟨e, he, he1, rfl⟩ ⟨f, hf, hf1, rfl⟩
    exact ⟨e * f, S.mul_mem he hf, by rw [map_mul]; exact mul_le_one' he1 hf1, res_mul he1 hf1⟩
  one_mem' := ⟨1, S.one_mem, by rw [map_one], res_one⟩
  add_mem' := by
    rintro _ _ ⟨e, he, he1, rfl⟩ ⟨f, hf, hf1, rfl⟩
    exact ⟨e + f, S.add_mem he hf, (v.map_add e f).trans (max_le he1 hf1), res_add he1 hf1⟩
  zero_mem' := ⟨0, S.zero_mem, by rw [map_zero]; exact zero_le, res_zero⟩
  neg_mem' := by
    rintro _ ⟨e, he, he1, rfl⟩
    exact ⟨-e, S.neg_mem he, by rwa [Valuation.map_neg], res_neg he1⟩
  inv_mem' := by
    rintro _ ⟨e, he, he1, rfl⟩
    by_cases h0 : res v e = 0
    · rw [h0, inv_zero]
      exact ⟨0, S.zero_mem, by rw [map_zero]; exact zero_le, res_zero⟩
    have h1 : v e = 1 := (res_ne_zero_iff he1).1 h0
    have he0 : e ≠ 0 := fun h => by simp [h] at h1
    have hi1 : v e⁻¹ ≤ 1 := by rw [map_inv₀, h1, inv_one]
    refine ⟨e⁻¹, S.inv_mem he, hi1, eq_inv_of_mul_eq_one_right ?_⟩
    rw [← res_mul he1 hi1, mul_inv_cancel₀ he0, res_one]

theorem mem_resSubfield {S : Subfield P} {c : ResidueField v} :
    c ∈ resSubfield v S ↔ ∃ e ∈ S, v e ≤ 1 ∧ res v e = c :=
  Iff.rfl

theorem resSubfield_mono {S T : Subfield P} (h : S ≤ T) : resSubfield v S ≤ resSubfield v T :=
  fun _ ⟨e, he, he1, hec⟩ => ⟨e, h he, he1, hec⟩

/-- **The residue field of an algebraically closed subfield**, for monic polynomials. Let `S` be an algebraically closed subfield of `P` and `p` a monic polynomial over the residue field whose coefficients are residues of elements of `S`. Then every root `c` of `p` is the residue of an element of `S` of absolute value at most `1`: a lift `ĉ` of `c` has `v (Q(ĉ)) < 1` for the lift `Q` of `p` over `S`, and `Q(ĉ)` is the product of the `ĉ - r` over the roots `r ∈ S` of `Q`. -/
theorem mem_resSubfield_of_monic {S : Subfield P} [IsAlgClosed S] {p : (ResidueField v)[X]}
    (hp : p.Monic) (hcoeff : ∀ i, p.coeff i ∈ resSubfield v S) {c : ResidueField v}
    (hc : p.eval c = 0) : c ∈ resSubfield v S := by
  set n := p.natDegree
  choose b hbS hb1 hbr using hcoeff
  let φ : S →+* P := S.subtype
  let Q : S[X] := X ^ n + ∑ i : Fin n, C (⟨b i, hbS i⟩ : S) * X ^ (i : ℕ)
  have hQm : Q.Monic := monic_X_pow_add (degree_sum_fin_lt _)
  have hQ : ∀ y, Q.eval₂ φ y = y ^ n + ∑ i : Fin n, b i * y ^ (i : ℕ) := fun y => by
    simp [Q, φ, eval₂_finsetSum]
  have hroot : ∀ r ∈ Q.roots, v (φ r) ≤ 1 := by
    intro r hr
    refine valuation_le_one_of_root (n := n) (b := fun i : Fin n => b i) (fun i => hb1 i) ?_
    rw [← hQ, eval₂_hom, (mem_roots hQm.ne_zero).1 hr, map_zero]
  obtain ⟨ĉ, hĉ1, rfl⟩ := exists_res_eq c
  have hlt : v (Q.eval₂ φ ĉ) < 1 := by
    rw [← res_eq_zero_iff, hQ, res_monic_eval (b := fun i : Fin n => b i) (fun i => hb1 i) hĉ1, ← hc, eval_eq_of_monic hp]
    · simp only [hbr, n]
    · rw [hQ]
      refine (v.map_add _ _).trans (max_le (by rw [map_pow]; exact pow_le_one₀ zero_le hĉ1) ?_)
      refine Valuation.map_sum_le _ fun i _ => ?_
      rw [map_mul, map_pow]
      exact mul_le_one' (hb1 i) (pow_le_one₀ zero_le hĉ1)
  have hprod : Q.eval₂ φ ĉ = (Q.roots.map fun r => ĉ - φ r).prod := by
    conv_lhs => rw [(IsAlgClosed.splits Q).eq_prod_roots_of_monic hQm]
    rw [eval₂_multiset_prod, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun r _ => ?_
    simp
  by_contra hcS
  have hone : ∀ r ∈ Q.roots, v (ĉ - φ r) = 1 := by
    intro r hr
    have hle : v (ĉ - φ r) ≤ 1 := (v.map_sub _ _).trans (max_le hĉ1 (hroot r hr))
    refine le_antisymm hle (not_lt.1 fun h => hcS ⟨φ r, (r : S).2, hroot r hr, ?_⟩)
    exact ((res_eq_res_iff hĉ1 (hroot r hr)).2 h).symm
  rw [hprod, map_multiset_prod, Multiset.map_map, Multiset.prod_eq_one] at hlt
  · exact lt_irrefl _ hlt
  · intro y hy
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hy
    exact hone r hr

/-- **The residue field of an algebraically closed subfield is algebraically closed in the residue field of `P`.** Let `S` be an algebraically closed subfield of `P` and `A` a ring mapping injectively into the residue field of `S`. Then every residue `c` algebraic over `A` is the residue of an element of `S` of absolute value at most `1`. -/
theorem mem_resSubfield_of_isAlgebraic {S : Subfield P} [IsAlgClosed S] {A : Type*} [CommRing A]
    [Algebra A (ResidueField v)] (hinj : Function.Injective (algebraMap A (ResidueField v)))
    (hA : ∀ a : A, algebraMap A (ResidueField v) a ∈ resSubfield v S) {c : ResidueField v}
    (hc : IsAlgebraic A c) : c ∈ resSubfield v S := by
  obtain ⟨p, hp0, hpc⟩ := hc
  set P₀ := p.map (algebraMap A (ResidueField v))
  have hP₀ : P₀ ≠ 0 := (Polynomial.map_ne_zero_iff hinj).2 hp0
  have hcoeff₀ : ∀ i, P₀.coeff i ∈ resSubfield v S := fun i => by
    rw [coeff_map]
    exact hA _
  refine mem_resSubfield_of_monic (p := P₀ * C P₀.leadingCoeff⁻¹)
    (monic_mul_leadingCoeff_inv hP₀) (fun i => ?_) ?_
  · rw [coeff_mul_C]
    exact (resSubfield v S).mul_mem (hcoeff₀ i) ((resSubfield v S).inv_mem (hcoeff₀ _))
  · rw [eval_mul, eval_map, ← aeval_def, hpc, zero_mul]

end Subfield

section Value

/-- **The value group of an algebraically closed subfield.** Let `S` be an algebraically closed subfield of `P` and `T ⊆ S` a set whose nonzero elements have values with logarithms spanning `ℝ` over `ℚ`. Then every nonzero `x ∈ P` has `a ∈ S` with `v a = v x`. The logarithms of the values of `S` form a group closed under division by positive integers, since `S` has all roots. -/
theorem exists_valuation_eq_of_span {S : Subfield P} [IsAlgClosed S] {T : Set P} (hT : T ⊆ S)
    (hspan : Submodule.span ℚ ((fun f : P => Real.log (v f)) '' {f | f ∈ T ∧ f ≠ 0}) = ⊤)
    {x : P} (hx : x ≠ 0) : ∃ a ∈ S, v a = v x := by
  have hpos : ∀ {f : P}, f ≠ 0 → (0 : ℝ) < v f := fun hf =>
    NNReal.coe_pos.2 ((Valuation.pos_iff _).2 hf)
  let G : Set ℝ := {r | ∃ a ∈ S, a ≠ 0 ∧ Real.log (v a) = r}
  have hadd : ∀ r s, r ∈ G → s ∈ G → r + s ∈ G := by
    rintro r s ⟨a, ha, ha0, rfl⟩ ⟨b, hb, hb0, rfl⟩
    refine ⟨a * b, S.mul_mem ha hb, mul_ne_zero ha0 hb0, ?_⟩
    rw [map_mul, NNReal.coe_mul, Real.log_mul (hpos ha0).ne' (hpos hb0).ne']
  have hzero : (0 : ℝ) ∈ G := ⟨1, S.one_mem, one_ne_zero, by simp⟩
  have hneg : ∀ r, r ∈ G → -r ∈ G := by
    rintro r ⟨a, ha, ha0, rfl⟩
    refine ⟨a⁻¹, S.inv_mem ha, inv_ne_zero ha0, ?_⟩
    rw [map_inv₀, NNReal.coe_inv, Real.log_inv]
  have hint : ∀ r, r ∈ G → ∀ m : ℤ, (m : ℝ) * r ∈ G := by
    intro r hr m
    induction m using Int.induction_on with
    | zero => simpa using hzero
    | succ i hi =>
      convert hadd _ _ hi hr using 1
      push_cast
      ring
    | pred i hi =>
      convert hadd _ _ hi (hneg r hr) using 1
      push_cast
      ring
  have hdiv : ∀ r, r ∈ G → ∀ d : ℕ, 0 < d → r / d ∈ G := by
    rintro r ⟨a, ha, ha0, rfl⟩ d hd
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (⟨a, ha⟩ : S) hd
    have hz' : (z : P) ^ d = a := congrArg Subtype.val hz
    have hz0 : (z : P) ≠ 0 := fun h => ha0 (by rw [← hz', h, zero_pow hd.ne'])
    refine ⟨z, z.2, hz0, ?_⟩
    have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
    rw [← hz', map_pow, NNReal.coe_pow, Real.log_pow]
    field_simp
  have hG : ∀ r ∈ Submodule.span ℚ ((fun f : P => Real.log (v f)) '' {f | f ∈ T ∧ f ≠ 0}),
      r ∈ G := by
    intro r hr
    induction hr using Submodule.span_induction with
    | mem r hr =>
      obtain ⟨f, ⟨hfT, hf0⟩, rfl⟩ := hr
      exact ⟨f, hT hfT, hf0, rfl⟩
    | zero => exact hzero
    | add r s _ _ hr hs => exact hadd r s hr hs
    | smul q r _ hr =>
      have h := hdiv _ (hint r hr q.num) q.den q.pos
      rwa [show (q.num : ℝ) * r / q.den = q • r by rw [Rat.smul_def, Rat.cast_def]; ring] at h
  obtain ⟨a, ha, ha0, har⟩ := hG (Real.log (v x)) (hspan ▸ Submodule.mem_top)
  exact ⟨a, ha, NNReal.coe_injective (Real.log_injOn_pos (hpos ha0) (hpos hx) har)⟩

end Value

end Singularity.LargeField
