/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.MixedRadixValue
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Monic

/-!
# The mixed radix basis of the polynomials of bounded degree

Let `R` be a commutative ring, let `e : Fin n → ℕ`, let `dₗ = ∏_{m < l} eₘ` (so `d₀ = 1`) and let `D = ∏ₗ eₗ`. Let `Q₀, ..., Qₙ₋₁` be monic polynomials in `R[X]` with `deg Qₗ = dₗ`. The box is the set of the `α : Fin n → ℕ` with `αₗ < eₗ` for each `l`.

The file proves four statements.

1. The product `∏ₗ Qₗ ^ αₗ` is monic of degree `∑ₗ αₗ dₗ`.
2. The map `α ↦ ∑ₗ αₗ dₗ` is injective on the box, and its image is the set of the natural numbers less than `D`. This is the mixed radix expansion of the natural numbers less than `D`.
3. Each polynomial `f` with `natDegree f < D` is equal to `∑_α C (c α) * ∏ₗ Qₗ ^ αₗ`, with the sum over the box, for one and only one family `c` of coefficients on the box.
4. Let `v` be a valuation on `R[X]`, let the values of the constants be `0` or in a subgroup `H`, and let `v Qₗ = γₗ` with the hypothesis of `Singularity.valuation_sum_mul_prod_pow_eq_sup` on the `γₗ`. Then for each `f` with `natDegree f < D`, the value `v f` is the largest of the values `v (C (c α)) * ∏ₗ γₗ ^ αₗ` for the coefficients `c` of item 3, and `v f` is `0` or in `H ⊔ ⟨γ₀, ..., γₙ₋₁⟩`.

Thus, if each step is ramified, the values of the key polynomials and the values of the constants determine the valuation on the polynomials of degree less than `D`.

The valuations are multiplicative, as in the rest of the repository. Thus the minimum of the handbook is a maximum here, and the value infinity is `0` here.

## Main definitions

* `Singularity.mixedRadixWeight`: the weight `dₗ = ∏_{m < l} eₘ`.
* `Singularity.mixedRadixIndex`: the number `∑ₗ αₗ dₗ`.

## Main results

* `Singularity.monic_prod_pow` and `Singularity.natDegree_prod_pow_mixedRadix`: the product `∏ₗ Qₗ ^ αₗ` is monic of degree `∑ₗ αₗ dₗ`.
* `Singularity.mixedRadixIndex_injOn` and `Singularity.image_mixedRadixIndex`: the mixed radix expansion.
* `Singularity.exists_eq_sum_mixedRadix`: the existence of the expansion of `f` with `natDegree f < D`.
* `Singularity.eq_zero_of_sum_mixedRadix_eq_zero` and `Singularity.eq_of_sum_mixedRadix_eq`: the uniqueness of the coefficients on the box.
* `Singularity.existsUnique_sum_mixedRadix`: existence and uniqueness together.
* `Singularity.exists_valuation_eq_sup_mixedRadix` and `Singularity.zeroOrMem_valuation_of_natDegree_lt`: the value of `f` with `natDegree f < D`.

## The proof

* The degree of a product of monic polynomials is the sum of the degrees (`Polynomial.natDegree_prod_of_monic`).
* For `α` in the box, `∑ₗ αₗ dₗ` is the value of the equivalence `finPiFinEquiv` of Mathlib at the family `(αₗ)` of elements of `Fin eₗ`. This gives the injectivity and the image.
* Existence. The proof is by induction on `N ≤ D` for the polynomials `f` with `coeff f m = 0` for `m ≥ N`. Let `α` be the element of the box with `∑ₗ αₗ dₗ = N - 1`. Then `f - C (coeff f (N - 1)) * ∏ₗ Qₗ ^ αₗ` has no coefficient of degree `N - 1` or more.
* Uniqueness. Let the sum be `0` and let some `c α` with `α` in the box be nonzero. Take such an `α` with the largest degree `k = ∑ₗ αₗ dₗ`. The other terms with a nonzero coefficient have a degree less than `k`, by injectivity. Thus the coefficient of `X ^ k` in the sum is `c α`, which is not `0`. This is a contradiction.
* The value is `Singularity.valuation_sum_mul_prod_pow_eq_sup` for the expansion of item 3.

## What is not proved

* The file does not prove that key polynomials have the degrees `dₗ = ∏_{m < l} eₘ`. The degrees are a hypothesis.
* The file has no statement on the polynomials of degree `D` or more.
* The file does not prove that the hypothesis on the `γₗ` holds for a sequence of key polynomials.

## References

* [Mac36] S. MacLane, A construction for absolute values in polynomial rings, Trans. Amer. Math. Soc. 40 (1936).
* [Vaq07] M. Vaquié, Extension d'une valuation, Trans. Amer. Math. Soc. 359 (2007).
* The handbook, Volume 9.
-/

namespace Singularity

open Finset Polynomial

variable {n : ℕ}

section Radix

/-- The weight `dₗ = ∏_{m < l} eₘ` of the index `l` in the mixed radix with the digits `e`. -/
def mixedRadixWeight (e : Fin n → ℕ) (l : Fin n) : ℕ :=
  ∏ j : Fin l, e (Fin.castLE l.is_lt.le j)

/-- The number `∑ₗ αₗ dₗ` with the digits `αₗ` in the mixed radix with the digits `e`. -/
def mixedRadixIndex (e : Fin n → ℕ) (α : Fin n → ℕ) : ℕ :=
  ∑ l, α l * mixedRadixWeight e l

/-- The weight of the index `0` is `1`. -/
theorem mixedRadixWeight_zero (e : Fin (n + 1) → ℕ) : mixedRadixWeight e 0 = 1 := by
  simp [mixedRadixWeight]

/-- For `α` in the box, the number `∑ₗ αₗ dₗ` is the value of `finPiFinEquiv` at the family `(αₗ)` of elements of `Fin eₗ`. -/
theorem mixedRadixIndex_eq_finPiFinEquiv {e : Fin n → ℕ} {α : Fin n → ℕ}
    (hα : α ∈ Fintype.piFinset fun l => range (e l)) :
    mixedRadixIndex e α = (finPiFinEquiv
      (fun l => (⟨α l, mem_range.1 (Fintype.mem_piFinset.1 hα l)⟩ : Fin (e l))) : ℕ) := by
  rw [finPiFinEquiv_apply]
  rfl

/-- The map `α ↦ ∑ₗ αₗ dₗ` is injective on the box `∏ [0, eₗ)`. -/
theorem mixedRadixIndex_injOn (e : Fin n → ℕ) :
    Set.InjOn (mixedRadixIndex e) (Fintype.piFinset fun l => range (e l)) := by
  intro α hα β hβ h
  rw [mixedRadixIndex_eq_finPiFinEquiv (mem_coe.1 hα),
    mixedRadixIndex_eq_finPiFinEquiv (mem_coe.1 hβ)] at h
  have := finPiFinEquiv.injective (Fin.ext h)
  funext l
  exact congrArg Fin.val (congrFun this l)

/-- The image of the box `∏ [0, eₗ)` under the map `α ↦ ∑ₗ αₗ dₗ` is the set of the natural numbers less than `∏ₗ eₗ`. -/
theorem image_mixedRadixIndex (e : Fin n → ℕ) :
    (Fintype.piFinset fun l => range (e l)).image (mixedRadixIndex e) = range (∏ l, e l) := by
  ext k
  rw [mem_image, mem_range]
  constructor
  · rintro ⟨α, hα, rfl⟩
    rw [mixedRadixIndex_eq_finPiFinEquiv hα]
    exact Fin.is_lt _
  · intro hk
    set f := finPiFinEquiv.symm (⟨k, hk⟩ : Fin (∏ l, e l))
    have hα : (fun l => (f l : ℕ)) ∈ Fintype.piFinset fun l => range (e l) :=
      Fintype.mem_piFinset.2 fun l => mem_range.2 (f l).is_lt
    refine ⟨_, hα, ?_⟩
    rw [mixedRadixIndex_eq_finPiFinEquiv hα]
    simp only [Fin.eta, f, Equiv.apply_symm_apply]

end Radix

section Basis

variable {R : Type*} [CommRing R]

/-- A product `∏ₗ Qₗ ^ αₗ` of powers of monic polynomials is monic. -/
theorem monic_prod_pow {Q : Fin n → R[X]} (hQ : ∀ l, (Q l).Monic) (α : Fin n → ℕ) :
    (∏ l, Q l ^ α l).Monic :=
  monic_prod_of_monic _ _ fun l _ => (hQ l).pow (α l)

/-- If each `Qₗ` is monic of degree `dₗ = ∏_{m < l} eₘ`, then `∏ₗ Qₗ ^ αₗ` has the degree `∑ₗ αₗ dₗ`. -/
theorem natDegree_prod_pow_mixedRadix {Q : Fin n → R[X]} {e : Fin n → ℕ}
    (hQ : ∀ l, (Q l).Monic) (hdeg : ∀ l, (Q l).natDegree = mixedRadixWeight e l)
    (α : Fin n → ℕ) : (∏ l, Q l ^ α l).natDegree = mixedRadixIndex e α := by
  rw [natDegree_prod_of_monic _ _ fun l _ => (hQ l).pow (α l)]
  refine sum_congr rfl fun l _ => ?_
  rw [(hQ l).natDegree_pow, hdeg]

/-- The induction step of the existence. Let `N ≤ ∏ₗ eₗ` and let `coeff f m = 0` for each `m ≥ N`. Then `f` is a sum over the box of the terms `C (c α) * ∏ₗ Qₗ ^ αₗ`. -/
theorem exists_eq_sum_mixedRadix_of_coeff_eq_zero {Q : Fin n → R[X]} {e : Fin n → ℕ}
    (hQ : ∀ l, (Q l).Monic) (hdeg : ∀ l, (Q l).natDegree = mixedRadixWeight e l) :
    ∀ N ≤ ∏ l, e l, ∀ f : R[X], (∀ m, N ≤ m → f.coeff m = 0) →
      ∃ c : (Fin n → ℕ) → R,
        f = ∑ α ∈ Fintype.piFinset (fun l => range (e l)), C (c α) * ∏ l, Q l ^ α l := by
  intro N
  induction N with
  | zero =>
    intro _ f hf
    refine ⟨0, ?_⟩
    ext m
    simp [hf m (Nat.zero_le m)]
  | succ N ih =>
    intro hN f hf
    obtain ⟨α, hα, hαN⟩ : ∃ α ∈ Fintype.piFinset (fun l => range (e l)),
        mixedRadixIndex e α = N := by
      have : N ∈ range (∏ l, e l) := mem_range.2 hN
      rw [← image_mixedRadixIndex] at this
      exact mem_image.1 this
    have hP : (∏ l, Q l ^ α l).natDegree = N :=
      (natDegree_prod_pow_mixedRadix hQ hdeg α).trans hαN
    obtain ⟨c, hc⟩ := ih (Nat.le_of_succ_le hN) (f - C (f.coeff N) * ∏ l, Q l ^ α l)
      fun m hm => by
        rw [coeff_sub, coeff_C_mul]
        rcases hm.lt_or_eq with hlt | rfl
        · rw [hf m hlt, coeff_eq_zero_of_natDegree_lt (hP.trans_lt hlt), mul_zero, sub_zero]
        · rw [← hP, (monic_prod_pow hQ α).coeff_natDegree, mul_one, sub_self]
    refine ⟨c + (Pi.single α (f.coeff N) : (Fin n → ℕ) → R), ?_⟩
    have hs : ∑ β ∈ Fintype.piFinset (fun l => range (e l)),
        C ((Pi.single α (f.coeff N) : (Fin n → ℕ) → R) β) * ∏ l, Q l ^ β l = C (f.coeff N) * ∏ l, Q l ^ α l := by
      rw [sum_eq_single_of_mem α hα fun β _ hβ => by
        rw [Pi.single_eq_of_ne hβ, C_0, zero_mul], Pi.single_eq_same]
    simp only [Pi.add_apply, C_add, add_mul, sum_add_distrib]
    rw [hs, ← hc, sub_add_cancel]

/-- Existence. Let each `Qₗ` be monic of degree `dₗ = ∏_{m < l} eₘ`. Then each `f` with `natDegree f < ∏ₗ eₗ` is a sum over the box of the terms `C (c α) * ∏ₗ Qₗ ^ αₗ`. -/
theorem exists_eq_sum_mixedRadix {Q : Fin n → R[X]} {e : Fin n → ℕ}
    (hQ : ∀ l, (Q l).Monic) (hdeg : ∀ l, (Q l).natDegree = mixedRadixWeight e l) {f : R[X]}
    (hf : f.natDegree < ∏ l, e l) :
    ∃ c : (Fin n → ℕ) → R,
      f = ∑ α ∈ Fintype.piFinset (fun l => range (e l)), C (c α) * ∏ l, Q l ^ α l :=
  exists_eq_sum_mixedRadix_of_coeff_eq_zero hQ hdeg _ le_rfl f fun _ hm =>
    coeff_eq_zero_of_natDegree_lt (hf.trans_le hm)

/-- Let each `Qₗ` be monic of degree `dₗ = ∏_{m < l} eₘ`. If the sum over the box of the terms `C (c α) * ∏ₗ Qₗ ^ αₗ` is `0`, then `c α = 0` for each `α` in the box. -/
theorem eq_zero_of_sum_mixedRadix_eq_zero {Q : Fin n → R[X]} {e : Fin n → ℕ}
    (hQ : ∀ l, (Q l).Monic) (hdeg : ∀ l, (Q l).natDegree = mixedRadixWeight e l)
    {c : (Fin n → ℕ) → R}
    (h : ∑ α ∈ Fintype.piFinset (fun l => range (e l)), C (c α) * ∏ l, Q l ^ α l = 0) :
    ∀ α ∈ Fintype.piFinset (fun l => range (e l)), c α = 0 := by
  classical
  by_contra hne
  push Not at hne
  obtain ⟨α₁, hα₁, hc₁⟩ := hne
  set S := (Fintype.piFinset fun l => range (e l)).filter fun α => c α ≠ 0
  have hS : S.Nonempty := ⟨α₁, mem_filter.2 ⟨hα₁, hc₁⟩⟩
  obtain ⟨α₀, hα₀, hmax⟩ := exists_max_image S (mixedRadixIndex e) hS
  rw [mem_filter] at hα₀
  have hcoeff := congrArg (fun p => coeff p (mixedRadixIndex e α₀)) h
  simp only [finsetSum_coeff, coeff_C_mul, coeff_zero] at hcoeff
  rw [sum_eq_single_of_mem α₀ hα₀.1 ?_] at hcoeff
  · rw [← natDegree_prod_pow_mixedRadix hQ hdeg α₀, (monic_prod_pow hQ α₀).coeff_natDegree,
      mul_one] at hcoeff
    exact hα₀.2 hcoeff
  · intro β hβ hβα
    by_cases hcβ : c β = 0
    · rw [hcβ, zero_mul]
    · have hlt : mixedRadixIndex e β < mixedRadixIndex e α₀ :=
        lt_of_le_of_ne (hmax β (mem_filter.2 ⟨hβ, hcβ⟩)) fun heq =>
          hβα (mixedRadixIndex_injOn e (mem_coe.2 hβ) (mem_coe.2 hα₀.1) heq)
      rw [coeff_eq_zero_of_natDegree_lt
        ((natDegree_prod_pow_mixedRadix hQ hdeg β).trans_lt hlt), mul_zero]

/-- Uniqueness. Let each `Qₗ` be monic of degree `dₗ = ∏_{m < l} eₘ`. If two families `c` and `c'` give the same sum over the box, then `c α = c' α` for each `α` in the box. -/
theorem eq_of_sum_mixedRadix_eq {Q : Fin n → R[X]} {e : Fin n → ℕ}
    (hQ : ∀ l, (Q l).Monic) (hdeg : ∀ l, (Q l).natDegree = mixedRadixWeight e l)
    {c c' : (Fin n → ℕ) → R}
    (h : ∑ α ∈ Fintype.piFinset (fun l => range (e l)), C (c α) * ∏ l, Q l ^ α l =
      ∑ α ∈ Fintype.piFinset (fun l => range (e l)), C (c' α) * ∏ l, Q l ^ α l) :
    ∀ α ∈ Fintype.piFinset (fun l => range (e l)), c α = c' α := by
  have h0 := eq_zero_of_sum_mixedRadix_eq_zero hQ hdeg (c := c - c') (by
    simp only [Pi.sub_apply, C_sub, sub_mul, sum_sub_distrib, h, sub_self])
  exact fun α hα => sub_eq_zero.1 (h0 α hα)

/-- The basis. Let each `Qₗ` be monic of degree `dₗ = ∏_{m < l} eₘ`. Then each `f` with `natDegree f < ∏ₗ eₗ` is a sum over the box of the terms `C (c α) * ∏ₗ Qₗ ^ αₗ`, and each other family `c'` with this property is equal to `c` on the box. -/
theorem existsUnique_sum_mixedRadix {Q : Fin n → R[X]} {e : Fin n → ℕ}
    (hQ : ∀ l, (Q l).Monic) (hdeg : ∀ l, (Q l).natDegree = mixedRadixWeight e l) {f : R[X]}
    (hf : f.natDegree < ∏ l, e l) :
    ∃ c : (Fin n → ℕ) → R,
      f = ∑ α ∈ Fintype.piFinset (fun l => range (e l)), C (c α) * ∏ l, Q l ^ α l ∧
      ∀ c' : (Fin n → ℕ) → R,
        f = ∑ α ∈ Fintype.piFinset (fun l => range (e l)), C (c' α) * ∏ l, Q l ^ α l →
        ∀ α ∈ Fintype.piFinset (fun l => range (e l)), c' α = c α := by
  obtain ⟨c, hc⟩ := exists_eq_sum_mixedRadix hQ hdeg hf
  exact ⟨c, hc, fun c' hc' => eq_of_sum_mixedRadix_eq hQ hdeg (hc'.symm.trans hc)⟩

end Basis

section Value

variable {R : Type*} [CommRing R] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
  (v : Valuation R[X] Γ₀)

/-- Let the values of the constants be `0` or in `H`, let `v Qₗ = γₗ`, and let `γₗ ^ j` be outside `Γₗ = H ⊔ ⟨γₘ : m < l⟩` for `0 < j < eₗ`. If `f` is the sum over the box of the terms `C (c α) * ∏ₗ Qₗ ^ αₗ`, then `v f` is the largest of the values `v (C (c α)) * ∏ₗ γₗ ^ αₗ`. -/
theorem valuation_eq_sup_of_eq_sum_mixedRadix (H : Subgroup Γ₀ˣ)
    (hC : ∀ a : R, ZeroOrMem H (v (C a))) {Q : Fin n → R[X]} {γ : Fin n → Γ₀ˣ}
    (hQv : ∀ l, v (Q l) = γ l) {e : Fin n → ℕ}
    (hγ : ∀ l j, 0 < j → j < e l → γ l ^ j ∉ mixedRadixGroup H γ l) {f : R[X]}
    {c : (Fin n → ℕ) → R}
    (hfc : f = ∑ α ∈ Fintype.piFinset (fun l => range (e l)), C (c α) * ∏ l, Q l ^ α l) :
    v f = (Fintype.piFinset fun l => range (e l)).sup
      fun α => v (C (c α)) * ∏ l, (γ l : Γ₀) ^ α l := by
  rw [hfc]
  exact valuation_sum_mul_prod_pow_eq_sup v H hQv hγ fun α _ => hC (c α)

/-- The value of a polynomial of bounded degree. Let each `Qₗ` be monic of degree `dₗ = ∏_{m < l} eₘ`, let the values of the constants be `0` or in `H`, let `v Qₗ = γₗ`, and let `γₗ ^ j` be outside `Γₗ = H ⊔ ⟨γₘ : m < l⟩` for `0 < j < eₗ`. Then each `f` with `natDegree f < ∏ₗ eₗ` has an expansion `f = ∑_α C (c α) * ∏ₗ Qₗ ^ αₗ` over the box, and `v f` is the largest of the values `v (C (c α)) * ∏ₗ γₗ ^ αₗ`. -/
theorem exists_valuation_eq_sup_mixedRadix {Q : Fin n → R[X]} {e : Fin n → ℕ}
    (hQ : ∀ l, (Q l).Monic) (hdeg : ∀ l, (Q l).natDegree = mixedRadixWeight e l)
    (H : Subgroup Γ₀ˣ) (hC : ∀ a : R, ZeroOrMem H (v (C a))) {γ : Fin n → Γ₀ˣ}
    (hQv : ∀ l, v (Q l) = γ l)
    (hγ : ∀ l j, 0 < j → j < e l → γ l ^ j ∉ mixedRadixGroup H γ l) {f : R[X]}
    (hf : f.natDegree < ∏ l, e l) :
    ∃ c : (Fin n → ℕ) → R,
      f = ∑ α ∈ Fintype.piFinset (fun l => range (e l)), C (c α) * ∏ l, Q l ^ α l ∧
      v f = (Fintype.piFinset fun l => range (e l)).sup
        fun α => v (C (c α)) * ∏ l, (γ l : Γ₀) ^ α l := by
  obtain ⟨c, hc⟩ := exists_eq_sum_mixedRadix hQ hdeg hf
  exact ⟨c, hc, valuation_eq_sup_of_eq_sum_mixedRadix v H hC hQv hγ hc⟩

/-- Under the hypotheses of `exists_valuation_eq_sup_mixedRadix`, the value of each `f` with `natDegree f < ∏ₗ eₗ` is `0` or in `H ⊔ ⟨γ₀, ..., γₙ₋₁⟩`. -/
theorem zeroOrMem_valuation_of_natDegree_lt {Q : Fin n → R[X]} {e : Fin n → ℕ}
    (hQ : ∀ l, (Q l).Monic) (hdeg : ∀ l, (Q l).natDegree = mixedRadixWeight e l)
    (H : Subgroup Γ₀ˣ) (hC : ∀ a : R, ZeroOrMem H (v (C a))) {γ : Fin n → Γ₀ˣ}
    (hQv : ∀ l, v (Q l) = γ l)
    (hγ : ∀ l j, 0 < j → j < e l → γ l ^ j ∉ mixedRadixGroup H γ l) {f : R[X]}
    (hf : f.natDegree < ∏ l, e l) :
    ZeroOrMem (H ⊔ Subgroup.closure (Set.range γ)) (v f) := by
  obtain ⟨c, hc⟩ := exists_eq_sum_mixedRadix hQ hdeg hf
  rw [hc]
  exact zeroOrMem_valuation_sum_mul_prod_pow v H hQv hγ fun α _ => hC (c α)

end Value

end Singularity
