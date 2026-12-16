/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.Additive.ClosureMembership
import Singularity.Charts.Letter.Additive.Twisted

/-!
# Equal degrees on the graph of two additive covers and leading generators

Statement C, issue #1435 (R1 block B3.3). For two additive covers `Θ` and `Θ'` of the same word
family, a character vanishing on the identity component of the graph `Θ' z_left = Θ z_right` has a
zero left block exactly when its right block is zero, and then both blocks have the same degree.
Take a tuple `α` generic over a flat holding the coefficients and a point `s` outside the closure
`B'` of the flat and `α`, with `Θ z_right = h α s = Θ' z_left`. The value of the character at `z` is
fixed by the automorphisms fixing `B'`, so it lies in `B'`. A relation `a(s) + b(χ_left(z_left))`
in `B'` with `b ≠ 0` then gives the relation `a(s) - b(χ_right(z_right))` in `B'`, and the degree
condition of both covers applies; a zero block would give the relation `χ_other(z_other) ∈ B'`
with `a = 0`, which the degree condition rules out.

So the left and right blocks of such a character have the same degree bounds, and rows with the
property `Q` and invertible top matrices cut out the common zero locus of these characters.

* `mem_charDegreeLT_iff`: degree bounds through `characterDegree`.
* `additivePolyEval_mem_of_isFlat`: values over a flat.
* `characterDegree_inl_eq_inr` and `mem_charDegreeLT_inl_iff_inr`: equal degrees on the graph.
* `exists_leading_generators`: rows with invertible top matrices cutting out the zero locus.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

namespace Singularity.Charts.Letter

open Set Polynomial Dimension

universe u v w w'

section Degree

variable {κ : Type v} [Field κ] {ι : Type w} [Fintype ι]

/-- A character has all degrees below `d` when it is zero or its degree is below `d`. -/
theorem mem_charDegreeLT_iff {d : ℕ} {χ : ι → κ[X]} :
    χ ∈ charDegreeLT ι d ↔ χ = 0 ∨ characterDegree χ < d := by
  rw [mem_charDegreeLT]
  refine ⟨fun h => or_iff_not_imp_left.2 fun h0 => ?_, ?_⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h0
    have hd : 0 < d := Nat.pos_of_ne_zero fun hd =>
      hi (Polynomial.ext fun k => (h i k (by omega)).trans (coeff_zero k).symm)
    refine (Finset.sup_lt_iff hd).2 fun j _ => ?_
    by_contra hj
    push Not at hj
    exact absurd (h j _ hj) (leadingCoeff_ne_zero.2 fun e => by
      rw [e, natDegree_zero] at hj; omega)
  · rintro (rfl | h) i k hk
    · simp
    · exact coeff_eq_zero_of_natDegree_lt
        (((Finset.le_sup (Finset.mem_univ i)).trans_lt h).trans_le hk)

end Degree

section Graph

variable {L : Type u} {κ : Type v} [Field L] [Field κ] [Algebra L κ] [IsAlgClosed κ] (p : ℕ)
  [Fact p.Prime] [CharP κ p]

omit [Fact p.Prime] [CharP κ p] in
/-- An element fixed by the automorphisms fixing a flat lies in it; for values of p-polynomials. -/
theorem additivePolyEval_mem_of_isFlat {B : Set κ}
    (hB : (AlgebraicIndependent.matroid L κ).IsFlat B) {b : κ[X]} (hb : CoeffsMem B b) {x : κ}
    (hx : x ∈ B) : additivePolyEval p b x ∈ B :=
  (mem_iff_forall_fixingSubgroup_of_isFlat hB).2 fun τ hτ => by
    have hτx : τ x = x := (mem_fixingSubgroup_iff _).1 hτ x hx
    rw [hb.apply_additivePolyEval p hτ, hτx]

variable (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ) {G : Type w} [Group G]
  [MulDistribMulAction (κ ≃ₐ[L] κ) G] {N e : ℕ} {h : (Fin N → κ) → κ → G}
  {Θ Θ' : (Fin e → κ) → G} {S : Subgroup (Multiplicative (Fin e ⊕ Fin e → κ))}
include hinf

/-- On the identity component of the graph `Θ' z_left = Θ z_right` of two additive covers, a
character has a zero left block exactly when its right block is zero, and its two blocks have the
same degree. -/
theorem characterDegree_inl_eq_inr
    (hequi : ∀ (σ : κ ≃ₐ[L] κ) α s, Words.IsGenericTupleOver L ∅ α →
      σ • h α s = h (fun i => σ (α i)) (σ s))
    (hhadd : ∀ α, Words.IsGenericTupleOver L ∅ α → ∀ s t, h α (s + t) = h α s * h α t)
    (hΘ : ∀ (σ : κ ≃ₐ[L] κ) s, σ • Θ s = Θ fun l => σ (s l))
    (hΘ' : ∀ (σ : κ ≃ₐ[L] κ) s, σ • Θ' s = Θ' fun l => σ (s l))
    (hc : IsAdditiveCover p L h Θ) (hc' : IsAdditiveCover p L h Θ')
    (hS : ∀ z, z ∈ S ↔
      Θ' (fun l => z.toAdd (Sum.inl l)) = Θ fun l => z.toAdd (Sum.inr l))
    {χ : Fin e ⊕ Fin e → κ[X]} (hχ : χ ∈ charAnnihilator p (Multiplicative.toAdd ''
      (identityComponent (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) S : Set _))) :
    ((fun i => χ (Sum.inl i)) = 0 ↔ (fun i => χ (Sum.inr i)) = 0) ∧
      characterDegree (fun i => χ (Sum.inl i)) = characterDegree fun i => χ (Sum.inr i) := by
  obtain ⟨B, hB, hχB⟩ : ∃ B, IsFinFlat (AlgebraicIndependent.matroid L κ) B ∧
      ∀ i, CoeffsMem B (χ i) :=
    ⟨_, isFinFlat_closure ((AlgebraicIndependent.matroid L κ).isRkFinite_of_finite
      (finite_iUnion fun i => finite_range_coeff (χ i))), fun i n =>
      (AlgebraicIndependent.matroid L κ).subset_closure _ (subset_univ _)
        (mem_iUnion.2 ⟨i, n, rfl⟩)⟩
  obtain ⟨α, hα⟩ := Words.exists_isGenericTupleOver_of_not_isRkFinite hinf hB.2 (Fin N)
  have hα0 : Words.IsGenericTupleOver L ∅ α := hα.mono (empty_subset _)
  set B' := (AlgebraicIndependent.matroid L κ).closure (B ∪ range α)
  have hB' : IsFinFlat (AlgebraicIndependent.matroid L κ) B' := isFinFlat_closure
    (hB.2.union ((AlgebraicIndependent.matroid L κ).isRkFinite_of_finite (finite_range α)))
  have hBB' : B ∪ range α ⊆ B' := (AlgebraicIndependent.matroid L κ).subset_closure _
    (subset_univ _)
  have hfix : ∀ x, (∀ τ ∈ fixingSubgroup (κ ≃ₐ[L] κ) B', τ x = x) → x ∈ B' :=
    fun x => (mem_iff_forall_fixingSubgroup_of_isFlat hB'.1).2
  have hsub : ∀ x ∈ B', ∀ y ∈ B', x - y ∈ B' := fun x hx y hy => hfix _ fun τ hτ => by
    rw [map_sub, show τ x = x from (mem_fixingSubgroup_iff _).1 hτ x hx,
      show τ y = y from (mem_fixingSubgroup_iff _).1 hτ y hy]
  obtain ⟨s, hs⟩ : ∃ s, s ∉ B' := by
    by_contra hall
    push Not at hall
    exact hinf (hB'.2.subset fun y _ => hall y)
  have hgen : h α s ∈ genericValuesSubgroup L h := Subgroup.subset_closure ⟨α, s, hα0, rfl⟩
  obtain ⟨zR, hzR⟩ : h α s ∈ range Θ := by rw [hc.range_eq]; exact hgen
  obtain ⟨zL, hzL⟩ : h α s ∈ range Θ' := by rw [hc'.range_eq]; exact hgen
  have hz : Multiplicative.ofAdd (Sum.elim zL zR) ∈ S := (hS _).2 (hzL.trans hzR.symm)
  have hSτ : ∀ τ ∈ fixingSubgroup (κ ≃ₐ[L] κ) B', ∀ x ∈ S, τ • x ∈ S := fun τ _ x hx => by
    refine (hS _).2 ?_
    change Θ' (fun l => τ (x.toAdd (Sum.inl l))) = Θ fun l => τ (x.toAdd (Sum.inr l))
    rw [← hΘ', ← hΘ, (hS x).1 hx]
  have hχB' : ∀ i, CoeffsMem B' (χ i) := fun i n => hBB' (Or.inl (hχB i n))
  have hcB' : characterEval p (fun i => χ (Sum.inl i)) zL +
      characterEval p (fun i => χ (Sum.inr i)) zR ∈ B' := by
    have hsplit : characterEval p χ (Sum.elim zL zR) = characterEval p
        (fun i => χ (Sum.inl i)) zL + characterEval p (fun i => χ (Sum.inr i)) zR := by
      simp only [characterEval, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    rw [← hsplit]
    refine hfix _ fun τ hτ => ?_
    have h0 := hχ _ ⟨_, smul_mul_inv_mem_identityComponent hB' hSτ hz hτ, rfl⟩
    rw [toAdd_mul, toAdd_inv, characterEval_add_right, characterEval_neg_right,
      ← sub_eq_add_neg, sub_eq_zero] at h0
    rw [map_characterEval_of_coeffsMem p hχB' hτ]
    exact h0
  have hg : ∀ τ ∈ fixingSubgroup (κ ≃ₐ[L] κ) B', ∀ t, τ • h α t = h α (τ t) := fun τ hτ t => by
    rw [hequi τ α t hα0]
    congr 1
    funext i
    exact (mem_fixingSubgroup_iff _).1 hτ _ (hBB' (Or.inr ⟨i, rfl⟩))
  have h1 : CoeffsMem B' 1 := fun n => hfix _ fun τ _ => by
    rw [coeff_one]
    split_ifs <;> simp
  have hzero : (0 : κ) ∈ B' := hfix 0 fun τ _ => map_zero τ
  have h0 : CoeffsMem B' 0 := fun n => by rw [coeff_zero]; exact hzero
  -- a nonzero block forces the other block to be nonzero
  have hne : ∀ (Θ₁ : (Fin e → κ) → G) (ψ ψ' : Fin e → κ[X]) (w w' : Fin e → κ),
      IsAdditiveCover p L h Θ₁ → Θ₁ w = h α s → (∀ l, CoeffsMem B (ψ l)) →
      characterEval p ψ w + characterEval p ψ' w' ∈ B' → ψ ≠ 0 → ψ' ≠ 0 := by
    rintro Θ₁ ψ ψ' w w' hc₁ hw hψ hrel hψ0 rfl
    rw [characterEval_zero_left, add_zero, ← additivePolyEval_one p (characterEval p ψ w),
      ← zero_add (additivePolyEval p 1 _), ← additivePolyEval_zero_left p s] at hrel
    exact (hc₁.degree B hB ψ hψ0 hψ α hα B' rfl s w hw hs 0 1 h0 h1 one_ne_zero hrel).1 rfl
  by_cases hL : (fun i => χ (Sum.inl i)) = 0
  · have hR : (fun i => χ (Sum.inr i)) = 0 := by
      by_contra hR
      exact hne Θ _ _ zR zL hc hzR (fun l => hχB (Sum.inr l)) (by rwa [add_comm]) hR hL
    exact ⟨iff_of_true hL hR, by rw [hL, hR]⟩
  have hR := hne Θ' _ _ zL zR hc' hzL (fun l => hχB (Sum.inl l)) hcB' hL
  refine ⟨iff_of_false hL hR, ?_⟩
  obtain ⟨a, b, ha, hb, hb0, hrel⟩ := exists_additivePolyEval_add_mem p hinf (h α) Θ' hB' hg
    (hhadd α hα0) hΘ' hc'.map_add hc'.isAlgebraic_of_eq_one (fun l => hχB' (Sum.inl l))
    hzL.symm hs
  have dL := (hc'.degree B hB _ hL (fun l => hχB (Sum.inl l)) α hα B' rfl s zL hzL hs a b ha hb
    hb0 hrel).2
  have hrel' : additivePolyEval p a s + additivePolyEval p (-b)
      (characterEval p (fun i => χ (Sum.inr i)) zR) ∈ B' := by
    have e : additivePolyEval p a s + additivePolyEval p (-b)
        (characterEval p (fun i => χ (Sum.inr i)) zR) =
        (additivePolyEval p a s + additivePolyEval p b
          (characterEval p (fun i => χ (Sum.inl i)) zL)) - additivePolyEval p b
          (characterEval p (fun i => χ (Sum.inl i)) zL +
            characterEval p (fun i => χ (Sum.inr i)) zR) := by
      rw [additivePolyEval_neg_left, additivePolyEval_add_right]
      ring
    rw [e]
    exact hsub _ hrel _ (additivePolyEval_mem_of_isFlat p hB'.1 hb hcB')
  have hnb : CoeffsMem B' (-b) := fun n => by
    rw [coeff_neg, ← zero_sub]
    exact hsub _ hzero _ (hb n)
  have dR := (hc.degree B hB _ hR (fun l => hχB (Sum.inr l)) α hα B' rfl s zR hzR hs a (-b) ha
    hnb (neg_ne_zero.2 hb0) hrel').2
  rw [natDegree_neg] at dR
  omega

/-- On the identity component of the graph of two additive covers, the left and right blocks of a
character vanishing there have the same degree bounds. -/
theorem mem_charDegreeLT_inl_iff_inr
    (hequi : ∀ (σ : κ ≃ₐ[L] κ) α s, Words.IsGenericTupleOver L ∅ α →
      σ • h α s = h (fun i => σ (α i)) (σ s))
    (hhadd : ∀ α, Words.IsGenericTupleOver L ∅ α → ∀ s t, h α (s + t) = h α s * h α t)
    (hΘ : ∀ (σ : κ ≃ₐ[L] κ) s, σ • Θ s = Θ fun l => σ (s l))
    (hΘ' : ∀ (σ : κ ≃ₐ[L] κ) s, σ • Θ' s = Θ' fun l => σ (s l))
    (hc : IsAdditiveCover p L h Θ) (hc' : IsAdditiveCover p L h Θ')
    (hS : ∀ z, z ∈ S ↔
      Θ' (fun l => z.toAdd (Sum.inl l)) = Θ fun l => z.toAdd (Sum.inr l))
    {χ : Fin e ⊕ Fin e → κ[X]} (hχ : χ ∈ charAnnihilator p (Multiplicative.toAdd ''
      (identityComponent (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) S : Set _))) (d : ℕ) :
    (fun i => χ (Sum.inl i)) ∈ charDegreeLT (Fin e) d ↔
      (fun i => χ (Sum.inr i)) ∈ charDegreeLT (Fin e) d := by
  obtain ⟨h0, hd⟩ := characterDegree_inl_eq_inr p hinf hequi hhadd hΘ hΘ' hc hc' hS hχ
  rw [mem_charDegreeLT_iff, mem_charDegreeLT_iff, h0, hd]

end Graph

section Leading

variable {κ : Type v} [Field κ] [IsAlgClosed κ] (p : ℕ) [Fact p.Prime] [CharP κ p] {σ : Type w}
  [Fintype σ] [DecidableEq σ]

/-- Characters on pairs of vectors vanishing on `Z`, whose left and right blocks have the same
degree bounds and which are spanned in every degree by those with the property `Q`, are cut out
by rows with the property `Q` whose left and right top coefficients are the `p ^ D l`-th powers of
invertible matrices. -/
theorem exists_leading_generators (Z : Set (σ ⊕ σ → κ)) (Q : (σ ⊕ σ → κ[X]) → Prop)
    (h1 : ∀ χ ∈ charAnnihilator p Z, ∀ d, (fun i => χ (Sum.inl i)) ∈ charDegreeLT σ d ↔
      (fun i => χ (Sum.inr i)) ∈ charDegreeLT σ d)
    (h2 : ∀ χ ∈ charAnnihilator p Z, ∀ d, χ ∈ charDegreeLT (σ ⊕ σ) d →
      χ ∈ Submodule.span κ {φ | (φ ∈ charAnnihilator p Z ∧ Q φ) ∧
        φ ∈ charDegreeLT (σ ⊕ σ) d})
    (h3 : ∀ i, ∃ χ ∈ charAnnihilator p Z, Q χ ∧ χ (Sum.inl i) ≠ 0 ∧
      ∀ j, j ≠ i → χ (Sum.inl j) = 0) :
    ∃ (ψ : σ → σ ⊕ σ → κ[X]) (D : σ → ℕ) (a b : Matrix σ σ κ),
      (∀ l, ψ l ∈ charAnnihilator p Z ∧ Q (ψ l)) ∧ IsUnit a ∧ IsUnit b ∧
      (∀ l i, (ψ l i).natDegree ≤ D l) ∧
      (∀ l i, (ψ l (Sum.inl i)).coeff (D l) = a l i ^ p ^ D l ∧
        (ψ l (Sum.inr i)).coeff (D l) = b l i ^ p ^ D l) ∧
      ∀ z, (∀ l, characterEval p (ψ l) z = 0) →
        ∀ χ ∈ charAnnihilator p Z, characterEval p χ z = 0 := by
  obtain ⟨ψ, D, a, h, hmin⟩ := exists_isLeadingSystem_min p (P := fun φ =>
    φ ∈ charAnnihilator p Z ∧ Q φ) fun i => by
    obtain ⟨χ, hχ, hQ, h0, hz⟩ := h3 i
    have hl : (fun j => χ (Sum.inl j)) ∈ charDegreeLT σ ((χ (Sum.inl i)).natDegree + 1) :=
      mem_charDegreeLT_of_natDegree_le fun j => by
        by_cases e : j = i
        · rw [e]
        · simp [hz j e]
    exact ⟨χ, ⟨hχ, hQ⟩, h0, hz, natDegree_le_of_mem_charDegreeLT ((h1 χ hχ _).1 hl)⟩
  choose b hb using fun l i => exists_pow_pow_eq p (D l) ((ψ l (Sum.inr i)).coeff (D l))
  refine ⟨ψ, D, a, Matrix.of b, fun l => h.1 l, (Matrix.isUnit_iff_isUnit_det _).2
    (isUnit_iff_ne_zero.2 h.2.1), (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2
    (det_ne_zero_of_isLeadingSystem p h1 h fun l i => (hb l i).symm)), h.2.2.1,
    fun l i => ⟨h.2.2.2 l i, (hb l i).symm⟩,
    characterEval_eq_zero_of_isLeadingSystem p h1 h2 h hmin⟩

end Leading

end Singularity.Charts.Letter
