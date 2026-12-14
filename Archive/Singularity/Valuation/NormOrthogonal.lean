/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.NormCosets

/-!
# Orthogonal families for an ultrametric norm on a vector space

Let `K` be a field with a valuation `v`, let `V` be a vector space over `K`, and let `N` be an ultrametric norm on `V` over `v`, as in `Singularity/Valuation/NormCosets.lean`. A family `x : ι → V` is orthogonal if the norm of each finite combination `∑ i ∈ s, c i • x i` is the largest of the values `v (c i) * N (x i)`. This file defines orthogonal families and proves their first properties. An orthogonal family of nonzero vectors is linearly independent. A family with norms in different cosets of the value group is orthogonal. A subfamily of an orthogonal family is orthogonal, and so is a family of multiples. The last result is an approximation lemma. If each vector of an orthogonal family of nonzero vectors is approximated by a vector of a subspace `W`, then the approximations are linearly independent, so the family has at most `dim W` elements. So if each nonzero vector of `V` is approximated by a vector of a proper subspace, then `V` has no orthogonal basis.

The valuations are multiplicative, as in the other files of the repository. So a larger additive norm in the handbook is a smaller value of `N` here. The handbook states orthogonality with a minimum of additive values, and here it is a maximum of multiplicative values. The statement "`w` approximates `x` better than `x` itself" is `N (x - w) < N x`.

## Main definitions

* `Singularity.NormOrthogonal v N x`: the family `x : ι → V` is orthogonal for `v` and `N`. For each finite set `s` of indices, each `c : ι → K` and each `i ∈ s`, `v (c i) * N (x i) ≤ N (∑ j ∈ s, c j • x j)`.

## Main results

* `Singularity.norm_sum_smul_le_sup'`: for each family, `N (∑ i ∈ s, c i • x i)` is at most the largest of the values `v (c i) * N (x i)`.
* `Singularity.NormOrthogonal.norm_sum_smul_eq_sup'` and `Singularity.normOrthogonal_iff`: a family is orthogonal if and only if `N (∑ i ∈ s, c i • x i)` is the largest of the values `v (c i) * N (x i)` for each nonempty finite set `s`.
* `Singularity.NormOrthogonal.linearIndependent` and `Singularity.NormOrthogonal.card_le_finrank`: an orthogonal family of nonzero vectors is linearly independent, and it has at most `dim V` elements.
* `Singularity.normOrthogonal_of_norm_cosets`: a family with norms in different cosets of the value group of `K` is orthogonal.
* `Singularity.NormOrthogonal.comp` and `Singularity.NormOrthogonal.smul`: a subfamily of an orthogonal family is orthogonal, and the family of the vectors `a i • x i` is orthogonal.
* `Singularity.NormOrthogonal.linearIndependent_of_norm_sub_lt`: the approximation lemma. If `x` is orthogonal, each `x i` is not `0`, and `N (x i - w i) < N (x i)` for each `i`, then `w` is linearly independent.
* `Singularity.NormOrthogonal.card_le_finrank_of_norm_sub_lt`: if moreover each `w i` is in a subspace `W`, then the family has at most `dim W` elements.
* `Singularity.not_normOrthogonal_of_forall_exists_norm_sub_lt` and `Singularity.not_normOrthogonal_basis_of_forall_exists_norm_sub_lt`: if `W` is a proper subspace and each nonzero `y : V` has a `w ∈ W` with `N (y - w) < N y`, then no orthogonal family of nonzero vectors has `dim V` elements, and no basis of `V` is orthogonal.

## The proof

The ultrametric inequality gives `N (∑ i ∈ s, c i • x i) ≤ max (v (c i) * N (x i))` for each family. So the definition, which asks only for the other bound, gives the equality with `Finset.sup'`. If `x` is orthogonal, `c i ≠ 0` and `x i ≠ 0`, then `0 < v (c i) * N (x i) ≤ N (∑ j ∈ s, c j • x j)`, so the combination is not `0`. This gives the linear independence, and the bound on the number of vectors is the bound of Mathlib for a linearly independent family. The coset case is `Singularity.norm_sum_smul_eq_sup'`. For a subfamily `x ∘ f` with `f` injective, extend the coefficients by `0` outside the image of `f` and use the orthogonality of `x` on the image of `s`. For the multiples, `c i • a i • x i = (c i * a i) • x i` and `v (c i) * N (a i • x i) = v (c i * a i) * N (x i)`.

For the approximation lemma, let `∑ j ∈ s, c j • w j = 0` with `c i ≠ 0` for some `i ∈ s`. Let `k ∈ s` be an index with the largest value `b = v (c k) * N (x k)`. Then `b ≠ 0`. The sum `∑ j ∈ s, c j • x j` is `∑ j ∈ s, c j • (x j - w j)`. Each term of the second sum has norm `v (c j) * N (x j - w j)`. This is `0` if `c j = 0`, and less than `v (c j) * N (x j) ≤ b` if `c j ≠ 0`. So the sum has norm less than `b`. But orthogonality gives `b ≤ N (∑ j ∈ s, c j • x j)`, a contradiction. The vectors `w i` of `W` are then a linearly independent family in `W`, so there are at most `dim W` of them. If each nonzero vector has an approximation in `W` and `x` is an orthogonal family of `dim V` nonzero vectors, then `dim V ≤ dim W`, and this is false for a proper subspace.

## The choices

* The definition asks only for the lower bound `v (c i) * N (x i) ≤ N (∑ j ∈ s, c j • x j)` for each `i ∈ s`. So it does not need the nonemptiness of `s` that `Finset.sup'` needs, and the empty set gives no condition. The upper bound holds for each family, and `Singularity.normOrthogonal_iff` gives the form with `Finset.sup'`.
* The definition does not need that `N` is a norm. The results that need it take the hypothesis `hN : ValuedNorm v N`.
* An orthogonal family can contain `0`. The results on linear independence ask for `x i ≠ 0`. So the multiples `a i • x i` are orthogonal for each `a : ι → K`, also when some `a i` is `0`.
* The coset case does not ask for `x i ≠ 0`. The hypothesis is the coset hypothesis of `Singularity.linearIndependent_of_norm_cosets`.
* The approximation lemma states the linear independence for any index type. The bound by `dim W` and the statements on proper subspaces are for a finite index type and a finite dimensional `V`. The statement on proper subspaces takes the hypothesis `Module.finrank K W < Module.finrank K V`. A basis is a `Module.Basis ι K V` with `ι` finite.

## What is not proved

* The file proves only linear algebra over a valued field. It does not construct the norm on the differentials of a field, and it does not prove that a given field has an orthogonal basis or has no orthogonal basis.
* The file does not prove a statement on resolution of singularities. Problem 6.11.13 of the handbook stays open, and this file does not prove a part of a proof of it.
* Local uniformization in characteristic `p` in dimension 4 or more is open. This file does not prove it.

## References

* The handbook, Volume 9, Section 6.19, "The norm of the differentials and the distances".
* A. J. Engler and A. Prestel, Valued Fields, Springer (2005), Section 3.2.
-/

namespace Singularity

variable {K Γ₀ V ι : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]
  [AddCommGroup V] [Module K V]

/-- **NormOrthogonal.** The family `x : ι → V` is orthogonal for the valuation `v` and the norm `N`: for each finite set `s` of indices, each `c : ι → K` and each `i ∈ s`, `v (c i) * N (x i) ≤ N (∑ j ∈ s, c j • x j)`. For a norm the other bound always holds, so the norm of a combination is the largest of the values `v (c i) * N (x i)`. -/
def NormOrthogonal (v : Valuation K Γ₀) (N : V → Γ₀) (x : ι → V) : Prop :=
  ∀ (s : Finset ι) (c : ι → K), ∀ i ∈ s, v (c i) * N (x i) ≤ N (∑ j ∈ s, c j • x j)

variable {v : Valuation K Γ₀} {N : V → Γ₀}

/-- **norm_sum_smul_le_sup'.** For each family `x` and each nonempty finite set `s`, the norm of `∑ i ∈ s, c i • x i` is at most the largest of the values `v (c i) * N (x i)`. -/
theorem norm_sum_smul_le_sup' (hN : ValuedNorm v N) (x : ι → V) {s : Finset ι}
    (hs : s.Nonempty) (c : ι → K) :
    N (∑ i ∈ s, c i • x i) ≤ s.sup' hs fun i => v (c i) * N (x i) :=
  hN.map_sum_le fun i hi => by
    show N (c i • x i) ≤ _
    rw [hN.map_smul]
    exact Finset.le_sup' (fun i => v (c i) * N (x i)) hi

/-- **NormOrthogonal.norm_sum_smul_eq_sup'.** If `x` is orthogonal, then for each nonempty finite set `s` the norm of `∑ i ∈ s, c i • x i` is the largest of the values `v (c i) * N (x i)`. -/
theorem NormOrthogonal.norm_sum_smul_eq_sup' (hN : ValuedNorm v N) {x : ι → V}
    (hx : NormOrthogonal v N x) {s : Finset ι} (hs : s.Nonempty) (c : ι → K) :
    N (∑ i ∈ s, c i • x i) = s.sup' hs fun i => v (c i) * N (x i) :=
  le_antisymm (norm_sum_smul_le_sup' hN x hs c) (Finset.sup'_le hs _ fun i hi => hx s c i hi)

/-- **normOrthogonal_iff.** A family `x` is orthogonal if and only if for each nonempty finite set `s` and each `c : ι → K` the norm of `∑ i ∈ s, c i • x i` is the largest of the values `v (c i) * N (x i)`. -/
theorem normOrthogonal_iff (hN : ValuedNorm v N) {x : ι → V} :
    NormOrthogonal v N x ↔ ∀ (s : Finset ι) (hs : s.Nonempty) (c : ι → K),
      N (∑ i ∈ s, c i • x i) = s.sup' hs fun i => v (c i) * N (x i) := by
  refine ⟨fun hx s hs c => hx.norm_sum_smul_eq_sup' hN hs c, fun h s c i hi => ?_⟩
  rw [h s ⟨i, hi⟩ c]
  exact Finset.le_sup' (fun i => v (c i) * N (x i)) hi

/-- **NormOrthogonal.norm_sum_smul_ne_zero.** If `x` is an orthogonal family of nonzero vectors and `c i ≠ 0` for some `i ∈ s`, then `∑ j ∈ s, c j • x j` has a nonzero norm. -/
theorem NormOrthogonal.norm_sum_smul_ne_zero (hN : ValuedNorm v N) {x : ι → V}
    (hx : NormOrthogonal v N x) (hx0 : ∀ i, x i ≠ 0) {s : Finset ι} (c : ι → K) {i : ι}
    (hi : i ∈ s) (hci : c i ≠ 0) : N (∑ j ∈ s, c j • x j) ≠ 0 := by
  have h0 : v (c i) * N (x i) ≠ 0 :=
    mul_ne_zero ((Valuation.ne_zero_iff v).2 hci) fun h => hx0 i (hN.eq_zero _ h)
  exact zero_lt_iff.1 (lt_of_lt_of_le (zero_lt_iff.2 h0) (hx s c i hi))

/-- **NormOrthogonal.linearIndependent.** An orthogonal family of nonzero vectors is linearly independent over `K`. -/
theorem NormOrthogonal.linearIndependent (hN : ValuedNorm v N) {x : ι → V}
    (hx : NormOrthogonal v N x) (hx0 : ∀ i, x i ≠ 0) : LinearIndependent K x :=
  linearIndependent_iff'.2 fun _ c h _ hi => by
    by_contra hci
    exact hx.norm_sum_smul_ne_zero hN hx0 c hi hci (by rw [h, hN.map_zero])

/-- **NormOrthogonal.card_le_finrank.** If `V` is finite dimensional over `K`, a finite orthogonal family of nonzero vectors has at most `dim V` elements. -/
theorem NormOrthogonal.card_le_finrank [FiniteDimensional K V] [Fintype ι]
    (hN : ValuedNorm v N) {x : ι → V} (hx : NormOrthogonal v N x) (hx0 : ∀ i, x i ≠ 0) :
    Fintype.card ι ≤ Module.finrank K V :=
  (hx.linearIndependent hN hx0).fintype_card_le_finrank

/-- **normOrthogonal_of_norm_cosets.** A family whose norms lie in different cosets of the value group of `K` is orthogonal. -/
theorem normOrthogonal_of_norm_cosets (hN : ValuedNorm v N) {x : ι → V}
    (hx : ∀ i j, i ≠ j → ∀ c : K, c ≠ 0 → N (x i) ≠ v c * N (x j)) :
    NormOrthogonal v N x :=
  (normOrthogonal_iff hN).2 fun _ hs c => norm_sum_smul_eq_sup' hN hx hs c

/-- **NormOrthogonal.comp.** A subfamily of an orthogonal family is orthogonal: if `x` is orthogonal and `f` is injective, then `x ∘ f` is orthogonal. -/
theorem NormOrthogonal.comp {ι' : Type*} {x : ι → V} (hx : NormOrthogonal v N x) (f : ι' → ι)
    (hf : Function.Injective f) : NormOrthogonal v N (x ∘ f) := by
  intro s c i hi
  have h := hx (s.map ⟨f, hf⟩) (Function.extend f c 0) (f i)
    (Finset.mem_map_of_mem ⟨f, hf⟩ hi)
  rw [Finset.sum_map] at h
  simp only [Function.Embedding.coeFn_mk, hf.extend_apply] at h
  exact h

/-- **NormOrthogonal.smul.** If `x` is orthogonal, then the family of the vectors `a i • x i` is orthogonal for each `a : ι → K`. -/
theorem NormOrthogonal.smul (hN : ValuedNorm v N) {x : ι → V} (hx : NormOrthogonal v N x)
    (a : ι → K) : NormOrthogonal v N fun i => a i • x i := by
  intro s c i hi
  have h : v (c i * a i) * N (x i) ≤ N (∑ j ∈ s, (c j * a j) • x j) :=
    hx s (fun j => c j * a j) i hi
  rw [Valuation.map_mul, mul_assoc, ← hN.map_smul (a i) (x i)] at h
  simpa only [smul_smul] using h

/-- **NormOrthogonal.linearIndependent_of_norm_sub_lt.** The approximation lemma. Let `x` be an orthogonal family of nonzero vectors, and let `w` be a family with `N (x i - w i) < N (x i)` for each `i`. Then `w` is linearly independent over `K`. -/
theorem NormOrthogonal.linearIndependent_of_norm_sub_lt (hN : ValuedNorm v N) {x : ι → V}
    (hx : NormOrthogonal v N x) (hx0 : ∀ i, x i ≠ 0) {w : ι → V}
    (hw : ∀ i, N (x i - w i) < N (x i)) : LinearIndependent K w := by
  refine linearIndependent_iff'.2 fun s c h i hi => ?_
  by_contra hci
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image s (fun j => v (c j) * N (x j)) ⟨i, hi⟩
  have hb : v (c k) * N (x k) ≠ 0 := by
    have h0 : v (c i) * N (x i) ≠ 0 :=
      mul_ne_zero ((Valuation.ne_zero_iff v).2 hci) fun h => hx0 i (hN.eq_zero _ h)
    exact zero_lt_iff.1 (lt_of_lt_of_le (zero_lt_iff.2 h0) (hmax i hi))
  have hsum : ∑ j ∈ s, c j • x j = ∑ j ∈ s, c j • (x j - w j) := by
    simp only [smul_sub, Finset.sum_sub_distrib, h, sub_zero]
  have hlt : N (∑ j ∈ s, c j • (x j - w j)) < v (c k) * N (x k) := by
    refine hN.map_sum_lt hb fun j hj => ?_
    show N (c j • (x j - w j)) < v (c k) * N (x k)
    rw [hN.map_smul]
    rcases eq_or_ne (c j) 0 with hcj | hcj
    · rw [hcj, Valuation.map_zero, zero_mul]
      exact zero_lt_iff.2 hb
    · exact lt_of_lt_of_le
        (mul_lt_mul_of_pos_left (hw j) (zero_lt_iff.2 ((Valuation.ne_zero_iff v).2 hcj)))
        (hmax j hj)
  have hle : v (c k) * N (x k) ≤ N (∑ j ∈ s, c j • x j) := hx s c k hk
  rw [hsum] at hle
  exact lt_irrefl _ (lt_of_le_of_lt hle hlt)

/-- **NormOrthogonal.card_le_finrank_of_norm_sub_lt.** Let `V` be finite dimensional, let `W` be a subspace, let `x` be a finite orthogonal family of nonzero vectors, and let `w` be a family of vectors of `W` with `N (x i - w i) < N (x i)` for each `i`. Then the family has at most `dim W` elements. -/
theorem NormOrthogonal.card_le_finrank_of_norm_sub_lt [FiniteDimensional K V] [Fintype ι]
    (hN : ValuedNorm v N) {x : ι → V} (hx : NormOrthogonal v N x) (hx0 : ∀ i, x i ≠ 0)
    (W : Submodule K V) {w : ι → V} (hwW : ∀ i, w i ∈ W)
    (hw : ∀ i, N (x i - w i) < N (x i)) : Fintype.card ι ≤ Module.finrank K W := by
  have h : LinearIndependent K (W.subtype ∘ fun i => (⟨w i, hwW i⟩ : W)) :=
    hx.linearIndependent_of_norm_sub_lt hN hx0 hw
  exact (LinearIndependent.of_comp W.subtype h).fintype_card_le_finrank

/-- **not_normOrthogonal_of_forall_exists_norm_sub_lt.** Let `V` be finite dimensional and let `W` be a proper subspace. If each nonzero `y : V` has a `w ∈ W` with `N (y - w) < N y`, then no orthogonal family of nonzero vectors has `dim V` elements. -/
theorem not_normOrthogonal_of_forall_exists_norm_sub_lt [FiniteDimensional K V] [Fintype ι]
    (hN : ValuedNorm v N) (W : Submodule K V) (hW : Module.finrank K W < Module.finrank K V)
    (happrox : ∀ y : V, y ≠ 0 → ∃ w ∈ W, N (y - w) < N y) {x : ι → V} (hx0 : ∀ i, x i ≠ 0)
    (hcard : Fintype.card ι = Module.finrank K V) : ¬NormOrthogonal v N x := by
  intro hx
  choose w hwW hw using fun i => happrox (x i) (hx0 i)
  have h := hx.card_le_finrank_of_norm_sub_lt hN hx0 W hwW hw
  omega

/-- **not_normOrthogonal_basis_of_forall_exists_norm_sub_lt.** Let `W` be a proper subspace of `V`. If each nonzero `y : V` has a `w ∈ W` with `N (y - w) < N y`, then no finite basis of `V` is orthogonal. -/
theorem not_normOrthogonal_basis_of_forall_exists_norm_sub_lt [Fintype ι] (hN : ValuedNorm v N)
    (W : Submodule K V) (hW : Module.finrank K W < Module.finrank K V)
    (happrox : ∀ y : V, y ≠ 0 → ∃ w ∈ W, N (y - w) < N y) (b : Module.Basis ι K V) :
    ¬NormOrthogonal v N b := by
  haveI : FiniteDimensional K V := b.finiteDimensional_of_finite
  exact not_normOrthogonal_of_forall_exists_norm_sub_lt hN W hW happrox b.ne_zero
    (Module.finrank_eq_card_basis b).symm

end Singularity
