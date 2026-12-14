/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Data.Fintype.Pi

/-!
# The value of a mixed radix expansion

Let `v` be a valuation on a ring `R`, let `H` be a subgroup of the value group, and let `Q` be an element of `R` with `v Q = γ`. Let `e` be a natural number such that `γ ^ j` is not in `H` for `0 < j < e`. Let `a₀, ..., a_{e-1}` be elements of `R` whose values are `0` or in `H`. Then the values `v (aⱼ) * γ ^ j` of the nonzero terms of `∑ aⱼ Q ^ j` are pairwise distinct. Thus the value of the sum is the largest of these values, and this value is `0` or in `H ⊔ ⟨γ⟩`. In additive notation, `v(∑ aⱼ Q^j) = min_j (v(aⱼ) + jγ)`.

The file also proves the iterated form. Let `Q₁, ..., Qₙ` have values `γ₁, ..., γₙ` and let `e₁, ..., eₙ` be natural numbers such that `γₗ ^ j` is not in `Γₗ = H ⊔ ⟨γ₁, ..., γₗ₋₁⟩` for `0 < j < eₗ`. Then the map `α ↦ ∏ γₗ ^ αₗ` from the box `∏ [0, eₗ)` to the quotient by `H` is injective, and the value of `∑_α c_α ∏ Qₗ ^ αₗ` is the largest of the values `v (c_α) * ∏ γₗ ^ αₗ` if the values of the `c_α` are `0` or in `H`.

This is the reason why a valuation is determined, on the polynomials of bounded degree, by the values of a finite number of key polynomials when each step is ramified.

The valuations are multiplicative, as in the rest of the repository. Thus the minimum of the handbook is a maximum here, and the value infinity is `0` here.

## Main definitions

* `Singularity.ZeroOrMem`: the predicate "the value `x` is `0` or in the subgroup `H`".
* `Singularity.mixedRadixGroup`: the group `Γₗ = H ⊔ ⟨γₘ : m < l⟩` of the iterated form.

## Main results

* `Singularity.valuation_sum_eq_sup`: if the nonzero terms of a finite sum have pairwise distinct values, then the value of the sum is the largest value of a term. This is a `Finset.sup` form of `Singularity.exists_mem_valuation_sum_eq_of_ne` of `Singularity/Valuation/Temkin/PthRootRamified.lean`. The file does not import that module, so that it depends only on Mathlib.
* `Singularity.mul_pow_ne_mul_pow`: the values `h * γ ^ j` for `h ∈ H` and `j < e` are pairwise distinct.
* `Singularity.valuation_sum_mul_pow_eq_sup` and `Singularity.zeroOrMem_valuation_sum_mul_pow`: the value of `∑_{j < e} aⱼ Q ^ j` and the group that contains it.
* `Singularity.mixedRadix_injOn`: the map from the box `∏ [0, eₗ)` to `Γ₀ˣ ⧸ H` is injective.
* `Singularity.valuation_sum_mul_prod_pow_eq_sup` and `Singularity.zeroOrMem_valuation_sum_mul_prod_pow`: the value of `∑_α c_α ∏ Qₗ ^ αₗ` and the group that contains it.

## The proof

* Let `h * γ ^ j = h' * γ ^ j'` with `h, h' ∈ H` and `j < j' < e`. Then `γ ^ (j' - j) = h'⁻¹ * h` is in `H`, and `0 < j' - j < e`. This is false by hypothesis.
* For a sum, take a term of largest value. If this value is `0`, each term has value `0`. Otherwise each other term has a different value, so a strictly smaller value, and `Valuation.map_sum_eq_of_lt` applies.
* For the iterated form, let `α ≠ β` be in the box and let `m` be the largest index with `αₘ ≠ βₘ`. The quotient `(∏ γₗ ^ αₗ)⁻¹ * ∏ γₗ ^ βₗ` is a product of the factors `(γₗ ^ αₗ)⁻¹ * γₗ ^ βₗ`. The factors with `l < m` are in `Γₘ`, and the factors with `l > m` are `1`. So if the quotient is in `H`, then `(γₘ ^ αₘ)⁻¹ * γₘ ^ βₘ` is in `Γₘ`. This contradicts the hypothesis on `γₘ` and `eₘ`.

## What is not proved

The file does not connect the statements to key polynomials. It does not prove that a valuation on the polynomials of bounded degree is determined by the values of the key polynomials. The file gives only the computation of the value of one expansion with given coefficients.

## References

* [Mac36] S. MacLane, A construction for absolute values in polynomial rings, Trans. Amer. Math. Soc. 40 (1936).
* [Vaq07] M. Vaquié, Extension d'une valuation, Trans. Amer. Math. Soc. 359 (2007).
* The handbook, Volume 9.
-/

namespace Singularity

open Finset

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

section Predicate

/-- The value `x` is `0` or it is the image of an element of the subgroup `H` of `Γ₀ˣ`. -/
def ZeroOrMem (H : Subgroup Γ₀ˣ) (x : Γ₀) : Prop :=
  x = 0 ∨ ∃ h ∈ H, x = (h : Γ₀)

/-- The predicate `ZeroOrMem` is monotone in the subgroup. -/
theorem ZeroOrMem.mono {H G : Subgroup Γ₀ˣ} (hHG : H ≤ G) {x : Γ₀} (hx : ZeroOrMem H x) :
    ZeroOrMem G x := by
  rcases hx with hx | ⟨h, hh, rfl⟩
  · exact Or.inl hx
  · exact Or.inr ⟨h, hHG hh, rfl⟩

/-- The product of a value that is `0` or in `G` with an element of `G` is `0` or in `G`. -/
theorem ZeroOrMem.mul_units {G : Subgroup Γ₀ˣ} {x : Γ₀} (hx : ZeroOrMem G x) {g : Γ₀ˣ}
    (hg : g ∈ G) : ZeroOrMem G (x * g) := by
  rcases hx with rfl | ⟨h, hh, rfl⟩
  · exact Or.inl (zero_mul _)
  · exact Or.inr ⟨h * g, G.mul_mem hh hg, (Units.val_mul h g).symm⟩

/-- The largest of finitely many values that are `0` or in `G` is `0` or in `G`. -/
theorem zeroOrMem_finset_sup {G : Subgroup Γ₀ˣ} {ι : Type*} (s : Finset ι) {f : ι → Γ₀}
    (hf : ∀ i ∈ s, ZeroOrMem G (f i)) : ZeroOrMem G (s.sup f) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact Or.inl (by simp [bot_eq_zero])
  · obtain ⟨i, hi, he⟩ := exists_mem_eq_sup s hs f
    rw [he]
    exact hf i hi

end Predicate

section Sum

variable {R : Type*} [Ring R] (v : Valuation R Γ₀)

/-- If the nonzero terms of a finite sum have pairwise distinct values, then the value of the sum is the largest value of a term. -/
theorem valuation_sum_eq_sup {ι : Type*} {s : Finset ι} {f : ι → R}
    (hf : ∀ i ∈ s, ∀ j ∈ s, v (f i) = v (f j) → v (f i) ≠ 0 → i = j) :
    v (∑ i ∈ s, f i) = s.sup fun i => v (f i) := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [bot_eq_zero]
  obtain ⟨i, hi, hsup⟩ := exists_mem_eq_sup s hs fun i => v (f i)
  rw [hsup]
  by_cases h0 : v (f i) = 0
  · rw [h0]
    refine le_antisymm (v.map_sum_le fun j hj => ?_) zero_le
    rw [← h0, ← hsup]
    exact le_sup (f := fun i => v (f i)) hj
  · refine v.map_sum_eq_of_lt hi fun j hj => ?_
    rw [mem_sdiff, mem_singleton] at hj
    refine lt_of_le_of_ne ?_ fun heq => hj.2 (hf i hi j hj.1 heq.symm h0).symm
    rw [← hsup]
    exact le_sup (f := fun i => v (f i)) hj.1

end Sum

section Group

variable {M : Type*} [CommGroup M]

/-- If `h * a = h' * b` with `h` and `h'` in `G`, then `a⁻¹ * b` is in `G`. -/
theorem inv_mul_mem_of_mul_eq_mul {G : Subgroup M} {h h' a b : M} (hh : h ∈ G) (hh' : h' ∈ G)
    (hab : h * a = h' * b) : a⁻¹ * b ∈ G := by
  have hb : b = h'⁻¹ * (h * a) := eq_inv_mul_of_mul_eq hab.symm
  have : a⁻¹ * b = h'⁻¹ * h := by
    rw [hb, mul_comm h a, ← mul_assoc, mul_comm a⁻¹, mul_assoc, inv_mul_cancel_left]
  rw [this]
  exact G.mul_mem (G.inv_mem hh') hh

/-- Let `γ ^ j` be outside `G` for `0 < j < e`. If `j, j' < e` and `(γ ^ j)⁻¹ * γ ^ j'` is in `G`, then `j = j'`. -/
theorem eq_of_inv_pow_mul_pow_mem {G : Subgroup M} {γ : M} {e : ℕ}
    (hγ : ∀ j, 0 < j → j < e → γ ^ j ∉ G) {j j' : ℕ} (hj : j < e) (hj' : j' < e)
    (hmem : (γ ^ j)⁻¹ * γ ^ j' ∈ G) : j = j' := by
  have key : ∀ i i', i < i' → i' < e → (γ ^ i)⁻¹ * γ ^ i' ∉ G := by
    intro i i' hii' hi' hm
    have : (γ ^ i)⁻¹ * γ ^ i' = γ ^ (i' - i) := by
      rw [inv_mul_eq_iff_eq_mul, ← pow_add, Nat.add_sub_cancel' hii'.le]
    exact hγ (i' - i) (Nat.sub_pos_of_lt hii') (lt_of_le_of_lt (Nat.sub_le _ _) hi')
      (this ▸ hm)
  rcases lt_trichotomy j j' with hlt | heq | hgt
  · exact absurd hmem (key j j' hlt hj')
  · exact heq
  · refine absurd ?_ (key j' j hgt hj)
    have := G.inv_mem hmem
    rwa [mul_inv_rev, inv_inv] at this

/-- Let `γ ^ j` be outside `G` for `0 < j < e`. For `j ≠ j'` less than `e` and `h, h'` in `G`, the elements `h * γ ^ j` and `h' * γ ^ j'` are distinct. -/
theorem mul_pow_ne_mul_pow {G : Subgroup M} {γ : M} {e : ℕ}
    (hγ : ∀ j, 0 < j → j < e → γ ^ j ∉ G) {j j' : ℕ} (hj : j < e) (hj' : j' < e)
    (hne : j ≠ j') {h h' : M} (hh : h ∈ G) (hh' : h' ∈ G) : h * γ ^ j ≠ h' * γ ^ j' :=
  fun heq => hne (eq_of_inv_pow_mul_pow_mem hγ hj hj' (inv_mul_mem_of_mul_eq_mul hh hh' heq))

end Group

section OneStep

variable {R : Type*} [Ring R] (v : Valuation R Γ₀)

/-- The value of `∑_{j < e} aⱼ Q ^ j` is the largest of the values `v (aⱼ) * γ ^ j`, if `v Q = γ`, if `γ ^ j` is not in `H` for `0 < j < e`, and if each `v (aⱼ)` is `0` or in `H`. -/
theorem valuation_sum_mul_pow_eq_sup (H : Subgroup Γ₀ˣ) {Q : R} {γ : Γ₀ˣ} (hQ : v Q = γ)
    {e : ℕ} (hγ : ∀ j, 0 < j → j < e → γ ^ j ∉ H) {a : ℕ → R}
    (ha : ∀ j < e, ZeroOrMem H (v (a j))) :
    v (∑ j ∈ range e, a j * Q ^ j) = (range e).sup fun j => v (a j) * (γ : Γ₀) ^ j := by
  have hv : ∀ j, v (a j * Q ^ j) = v (a j) * (γ : Γ₀) ^ j := fun j => by
    rw [v.map_mul, v.map_pow, hQ]
  simp only [← hv]
  refine valuation_sum_eq_sup v fun i hi j hj heq h0 => ?_
  rw [mem_range] at hi hj
  rw [hv, hv] at heq
  rw [hv] at h0
  rcases ha i hi with hai | ⟨h, hh, hai⟩
  · exact absurd (by rw [hai, zero_mul]) h0
  rcases ha j hj with haj | ⟨h', hh', haj⟩
  · exact absurd (by rw [heq, haj, zero_mul]) h0
  by_contra hne
  refine mul_pow_ne_mul_pow hγ hi hj hne hh hh' (Units.ext ?_)
  simpa [hai, haj] using heq

/-- Under the hypotheses of `valuation_sum_mul_pow_eq_sup`, the value of `∑_{j < e} aⱼ Q ^ j` is `0` or in `H ⊔ ⟨γ⟩`. -/
theorem zeroOrMem_valuation_sum_mul_pow (H : Subgroup Γ₀ˣ) {Q : R} {γ : Γ₀ˣ} (hQ : v Q = γ)
    {e : ℕ} (hγ : ∀ j, 0 < j → j < e → γ ^ j ∉ H) {a : ℕ → R}
    (ha : ∀ j < e, ZeroOrMem H (v (a j))) :
    ZeroOrMem (H ⊔ Subgroup.zpowers γ) (v (∑ j ∈ range e, a j * Q ^ j)) := by
  rw [valuation_sum_mul_pow_eq_sup v H hQ hγ ha]
  refine zeroOrMem_finset_sup _ fun j hj => ?_
  rw [← Units.val_pow_eq_pow_val]
  exact ((ha j (mem_range.1 hj)).mono le_sup_left).mul_units
    (Subgroup.mem_sup_right (Subgroup.pow_mem _ (Subgroup.mem_zpowers γ) j))

end OneStep

section Iterated

variable {n : ℕ}

/-- The group `Γₗ = H ⊔ ⟨γₘ : m < l⟩` generated by `H` and the elements `γₘ` of index less than `l`. -/
def mixedRadixGroup (H : Subgroup Γ₀ˣ) (γ : Fin n → Γ₀ˣ) (l : Fin n) : Subgroup Γ₀ˣ :=
  H ⊔ Subgroup.closure {x | ∃ m < l, γ m = x}

/-- Let `γₗ ^ j` be outside `Γₗ = H ⊔ ⟨γₘ : m < l⟩` for `0 < j < eₗ`. Then the map `α ↦ ∏ γₗ ^ αₗ` from the box `∏ [0, eₗ)` to `Γ₀ˣ ⧸ H` is injective. -/
theorem mixedRadix_injOn (H : Subgroup Γ₀ˣ) {γ : Fin n → Γ₀ˣ} {e : Fin n → ℕ}
    (hγ : ∀ l j, 0 < j → j < e l → γ l ^ j ∉ mixedRadixGroup H γ l) :
    Set.InjOn (fun α : Fin n → ℕ => (QuotientGroup.mk (∏ l, γ l ^ α l) : Γ₀ˣ ⧸ H))
      (Fintype.piFinset fun l => range (e l)) := by
  classical
  intro α hα β hβ hαβ
  simp only [mem_coe, Fintype.mem_piFinset, mem_range] at hα hβ
  have hmem := QuotientGroup.eq.1 hαβ
  by_contra hne
  have hD : (univ.filter fun l => α l ≠ β l).Nonempty := by
    by_contra hD
    refine hne (funext fun l => ?_)
    by_contra hl
    exact hD ⟨l, mem_filter.2 ⟨mem_univ l, hl⟩⟩
  set m := (univ.filter fun l => α l ≠ β l).max' hD
  have hm : α m ≠ β m := (mem_filter.1 (max'_mem _ hD)).2
  set f : Fin n → Γ₀ˣ := fun l => (γ l ^ α l)⁻¹ * γ l ^ β l
  have hprod : (∏ l, γ l ^ α l)⁻¹ * ∏ l, γ l ^ β l = ∏ l, f l := by
    rw [← prod_inv_distrib, ← prod_mul_distrib]
  have hrest : ∏ l ∈ univ.erase m, f l ∈ mixedRadixGroup H γ m := by
    refine Subgroup.prod_mem _ fun l hl => ?_
    rcases lt_or_gt_of_ne (ne_of_mem_erase hl) with hlt | hgt
    · have hγl : γ l ∈ mixedRadixGroup H γ m :=
        Subgroup.mem_sup_right (Subgroup.subset_closure ⟨l, hlt, rfl⟩)
      exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.pow_mem _ hγl _))
        (Subgroup.pow_mem _ hγl _)
    · have hl' : α l = β l := by
        by_contra hl'
        exact absurd (le_max' _ l (mem_filter.2 ⟨mem_univ l, hl'⟩)) (not_le.2 hgt)
      simp [f, hl']
  have hfm : f m ∈ mixedRadixGroup H γ m := by
    have h1 := mul_prod_erase univ f (mem_univ m)
    rw [← hprod] at h1
    rw [eq_mul_inv_of_mul_eq h1]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hmem) (Subgroup.inv_mem _ hrest)
  exact hm (eq_of_inv_pow_mul_pow_mem (hγ m) (hα m) (hβ m) hfm)

variable {R : Type*} [CommRing R] (v : Valuation R Γ₀)

/-- The iterated form. Let `v Qₗ = γₗ`, let `γₗ ^ j` be outside `Γₗ = H ⊔ ⟨γₘ : m < l⟩` for `0 < j < eₗ`, and let each `v (c α)` be `0` or in `H`. Then the value of `∑_α c α * ∏ Qₗ ^ αₗ` over the box `∏ [0, eₗ)` is the largest of the values `v (c α) * ∏ γₗ ^ αₗ`. -/
theorem valuation_sum_mul_prod_pow_eq_sup (H : Subgroup Γ₀ˣ) {Q : Fin n → R}
    {γ : Fin n → Γ₀ˣ} (hQ : ∀ l, v (Q l) = γ l) {e : Fin n → ℕ}
    (hγ : ∀ l j, 0 < j → j < e l → γ l ^ j ∉ mixedRadixGroup H γ l) {c : (Fin n → ℕ) → R}
    (hc : ∀ α ∈ Fintype.piFinset fun l => range (e l), ZeroOrMem H (v (c α))) :
    v (∑ α ∈ Fintype.piFinset (fun l => range (e l)), c α * ∏ l, Q l ^ α l) =
      (Fintype.piFinset fun l => range (e l)).sup
        fun α => v (c α) * ∏ l, (γ l : Γ₀) ^ α l := by
  have hv : ∀ α : Fin n → ℕ, v (c α * ∏ l, Q l ^ α l) =
      v (c α) * ((∏ l, γ l ^ α l : Γ₀ˣ) : Γ₀) := fun α => by
    simp [v.map_mul, map_prod, v.map_pow, hQ]
  have hv' : ∀ α : Fin n → ℕ, v (c α) * ∏ l, (γ l : Γ₀) ^ α l =
      v (c α * ∏ l, Q l ^ α l) := fun α => by
    simp [v.map_mul, map_prod, v.map_pow, hQ]
  simp only [hv']
  refine valuation_sum_eq_sup v fun α hα β hβ heq h0 => ?_
  rw [hv, hv] at heq
  rw [hv] at h0
  rcases hc α hα with hca | ⟨h, hh, hca⟩
  · exact absurd (by rw [hca, zero_mul]) h0
  rcases hc β hβ with hcb | ⟨h', hh', hcb⟩
  · exact absurd (by rw [heq, hcb, zero_mul]) h0
  refine mixedRadix_injOn H hγ (mem_coe.2 hα) (mem_coe.2 hβ) (QuotientGroup.eq.2 ?_)
  refine inv_mul_mem_of_mul_eq_mul hh hh' (Units.ext ?_)
  rw [Units.val_mul, Units.val_mul, ← hca, ← hcb, heq]

/-- Under the hypotheses of `valuation_sum_mul_prod_pow_eq_sup`, the value of `∑_α c α * ∏ Qₗ ^ αₗ` is `0` or in `H ⊔ ⟨γ₁, ..., γₙ⟩`. -/
theorem zeroOrMem_valuation_sum_mul_prod_pow (H : Subgroup Γ₀ˣ) {Q : Fin n → R}
    {γ : Fin n → Γ₀ˣ} (hQ : ∀ l, v (Q l) = γ l) {e : Fin n → ℕ}
    (hγ : ∀ l j, 0 < j → j < e l → γ l ^ j ∉ mixedRadixGroup H γ l) {c : (Fin n → ℕ) → R}
    (hc : ∀ α ∈ Fintype.piFinset fun l => range (e l), ZeroOrMem H (v (c α))) :
    ZeroOrMem (H ⊔ Subgroup.closure (Set.range γ))
      (v (∑ α ∈ Fintype.piFinset (fun l => range (e l)), c α * ∏ l, Q l ^ α l)) := by
  rw [valuation_sum_mul_prod_pow_eq_sup v H hQ hγ hc]
  refine zeroOrMem_finset_sup _ fun α hα => ?_
  have : ∏ l, (γ l : Γ₀) ^ α l = ((∏ l, γ l ^ α l : Γ₀ˣ) : Γ₀) := by simp
  rw [this]
  exact ((hc α hα).mono le_sup_left).mul_units (Subgroup.mem_sup_right
    (Subgroup.prod_mem _ fun l _ => Subgroup.pow_mem _ (Subgroup.subset_closure (Set.mem_range_self l)) _))

end Iterated

end Singularity
