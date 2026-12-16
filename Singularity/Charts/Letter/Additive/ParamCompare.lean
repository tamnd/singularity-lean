/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.Additive.ClosureMembership
import Singularity.Charts.Letter.Additive.Ore

/-!
# Comparing parametrizations by an additive map

Statement C, issue #1435 (R1 block B3.3). Let `Θ` be a map from `ι → κ` to a group with
`Θ (s + t) = Θ s * Θ t`. A parametrization of a map `f : κ → G` by `Θ` is a nonzero list `P`
with lists `Q l` such that `f (P t) = Θ (Q t)` for every `t`, where `P t` and `Q t` are the values
of the p-polynomials. Here `κ` is algebraically closed of characteristic `p`, so the Ore condition
of `Singularity/Charts/Letter/Additive/Ore.lean` holds over all of `κ`.

* `eq_zero_of_forall_eq_one_of_mem_closure`: when the kernel of `Θ` lies in the closure of a set
  of finite rank, a vector of p-polynomials with all its values in the kernel is zero.
* `exists_additiveComp_eq_of_param`: two parametrizations of the same map agree after composing
  on the right with suitable nonzero lists.
* `natDegree_sum_additiveComp_add_eq`: so a character composed with `Q` vanishes exactly when it
  vanishes composed with `Q'`, and the degrees differ by the difference of the degrees of `P`
  and `P'`.
* `det_topMatrix_ne_zero`: given parametrizations of the coordinates of `Θa` by `Θb` and of the
  coordinates of `Θb` by `Θa`, with `deg Q ≤ deg P` on both sides, the matrix of the
  coefficients of the `Q i l` at the degree of `P i` is invertible.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

namespace Singularity.Charts.Letter

open Set Polynomial

universe u v w w'

section Compare

variable (p : ℕ) {κ : Type v} [Field κ] [hp : Fact p.Prime] {G : Type w'} [Group G]

omit hp in
private theorem additivePolyToPoly_smul (c : κ) (a : κ[X]) :
    additivePolyToPoly p (c • a) = c • additivePolyToPoly p a := by
  simp only [additivePolyToPoly]
  rw [sum_smul_index]
  · simp only [Polynomial.sum, Finset.smul_sum, smul_monomial, smul_eq_mul]
  · exact fun _ => monomial_zero_right _

private theorem map_zero_eq_one {V : Type w} [AddGroup V] {Θ : V → G}
    (hadd : ∀ s t, Θ (s + t) = Θ s * Θ t) : Θ 0 = 1 :=
  mul_left_cancel (a := Θ 0) (by rw [mul_one, ← hadd, add_zero])

private theorem eq_one_of_eq {V : Type w} [AddGroup V] {Θ : V → G}
    (hadd : ∀ s t, Θ (s + t) = Θ s * Θ t) {a b : V} (h : Θ a = Θ b) : Θ (a - b) = 1 :=
  mul_right_cancel (b := Θ b) (by rw [one_mul, ← hadd, sub_add_cancel, h])

/-- Two additive maps that agree on `Pi.single i (x i)` and `y i` for every `i` agree on `x` and
the sum of the `y i`. -/
private theorem eq_sum_of_single {ι : Type w} [Fintype ι] [DecidableEq ι] {V : Type*}
    [AddCommGroup V] {Θa : (ι → κ) → G} {Θb : V → G} (ha : ∀ s t, Θa (s + t) = Θa s * Θa t)
    (hb : ∀ s t, Θb (s + t) = Θb s * Θb t) (x : ι → κ) (y : ι → V)
    (h : ∀ i, Θa (Pi.single i (x i)) = Θb (y i)) : Θa x = Θb (∑ i, y i) := by
  suffices key : ∀ s : Finset ι, Θa (∑ i ∈ s, Pi.single i (x i)) = Θb (∑ i ∈ s, y i) by
    rw [← key, Finset.univ_sum_single]
  intro s
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, map_zero_eq_one ha, map_zero_eq_one hb]
  | @insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, ha, hb, h, ih]

omit hp in
private theorem additivePolyEval_single {ι : Type w} [DecidableEq ι] (l₀ l : ι) (a : κ[X])
    (t : κ) : additivePolyEval p ((Pi.single l₀ a : ι → κ[X]) l) t =
      (Pi.single l₀ (additivePolyEval p a t) : ι → κ) l := by
  by_cases hl : l = l₀
  · subst hl
    simp only [Pi.single_eq_same]
  · simp only [Pi.single_eq_of_ne hl, additivePolyEval, support_zero, Finset.sum_empty]

variable [CharP κ p]

private theorem additiveComp_smul_left (c : κ) (a b : κ[X]) :
    additiveComp p (c • a) b = c • additiveComp p a b :=
  additivePolyToPoly_injective p (by
    simp only [additivePolyToPoly_additiveComp, additivePolyToPoly_smul, smul_comp])

private theorem additiveComp_sum_left {ι : Type w} (s : Finset ι) (a : ι → κ[X]) (b : κ[X]) :
    additiveComp p (∑ l ∈ s, a l) b = ∑ l ∈ s, additiveComp p (a l) b :=
  map_sum (AddMonoidHom.mk' (fun a => additiveComp p a b) fun a a' =>
    additiveComp_add_left p a a' b) a s

variable {L : Type u} [Field L] [Algebra L κ] [IsAlgClosed κ] {ι : Type w} [Fintype ι]

omit [CharP κ p] in
private theorem exists_pow_top (x : κ) (_ : x ∈ (⊤ : Subfield κ)) :
    ∃ y ∈ (⊤ : Subfield κ), y ^ p = x :=
  let ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq x hp.out.pos
  ⟨y, Subfield.mem_top y, hy⟩

omit [CharP κ p] [IsAlgClosed κ] in
/-- When the kernel of `Θ` lies in the closure of a set `S` of finite rank, a vector of
p-polynomials with all its values in the kernel is zero. -/
theorem eq_zero_of_forall_eq_one_of_mem_closure
    (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ) {Θ : (ι → κ) → G}
    {S : Set κ} (hS : (AlgebraicIndependent.matroid L κ).IsRkFinite S)
    (hk : ∀ z, Θ z = 1 → ∀ l, z l ∈ (AlgebraicIndependent.matroid L κ).closure S)
    {R : ι → κ[X]} (hR : ∀ t, Θ (fun l => additivePolyEval p (R l) t) = 1) : R = 0 := by
  set M := AlgebraicIndependent.matroid L κ
  set B := M.closure (S ∪ ⋃ l, ((R l).coeffs : Set κ))
  have hB : M.IsRkFinite B := (hS.union (M.isRkFinite_of_finite
    (finite_iUnion fun l => (R l).coeffs.finite_toSet))).closure
  obtain ⟨t, ht⟩ : ∃ t, t ∉ B := by
    by_contra! h
    exact hinf (hB.subset fun t _ => h t)
  funext l
  by_contra hl
  refine ht (mem_of_additivePolyEval_mem p (M.isFlat_closure _) hl (fun n => ?_)
    (M.closure_subset_closure subset_union_left (hk _ (hR t) l)))
  by_cases hn : (R l).coeff n = 0
  · rw [hn, AlgebraicIndependent.matroid_closure_eq]
    exact zero_mem _
  · exact M.subset_closure _ (subset_univ _) (Or.inr (mem_iUnion.2 ⟨l, coeff_mem_coeffs hn⟩))

variable {Θ : (ι → κ) → G} (hadd : ∀ s t, Θ (s + t) = Θ s * Θ t)
  (hN : ∀ R : ι → κ[X], (∀ t, Θ (fun l => additivePolyEval p (R l) t) = 1) → R = 0)
  {f : κ → G} {P P' : κ[X]} {Q Q' : ι → κ[X]} (hP : P ≠ 0) (hP' : P' ≠ 0)
  (hf : ∀ t, f (additivePolyEval p P t) = Θ fun l => additivePolyEval p (Q l) t)
  (hf' : ∀ t, f (additivePolyEval p P' t) = Θ fun l => additivePolyEval p (Q' l) t)
include hadd hN hP hP' hf hf'

omit [Fintype ι] in
/-- Two parametrizations `(P, Q)` and `(P', Q')` of the same map `f` by `Θ`, where no nonzero
vector of p-polynomials has all its values in the kernel of `Θ`, agree after composing on the
right: `P ∘ U = P' ∘ U'` and `Q l ∘ U = Q' l ∘ U'` with `U` and `U'` nonzero. -/
theorem exists_additiveComp_eq_of_param :
    ∃ U U' : κ[X], U ≠ 0 ∧ U' ≠ 0 ∧ additiveComp p P U = additiveComp p P' U' ∧
      ∀ l, additiveComp p (Q l) U = additiveComp p (Q' l) U' := by
  obtain ⟨U, U', -, -, hU, e⟩ := exists_additiveComp_eq_additiveComp p (E := ⊤)
    (exists_pow_top p) (b := P') (fun _ => Subfield.mem_top _) hP' (a := P)
    (fun _ => Subfield.mem_top _)
  have hU' : U' ≠ 0 := by
    rintro rfl
    exact additiveComp_ne_zero p hP hU (by rw [e, additiveComp_zero_right])
  refine ⟨U, U', hU, hU', e, fun l => sub_eq_zero.1 (congrFun (hN (fun l =>
    additiveComp p (Q l) U - additiveComp p (Q' l) U') fun t => ?_) l)⟩
  have h1 : (fun l => additivePolyEval p (additiveComp p (Q l) U - additiveComp p (Q' l) U') t) =
      (fun l => additivePolyEval p (Q l) (additivePolyEval p U t)) -
        fun l => additivePolyEval p (Q' l) (additivePolyEval p U' t) := by
    funext l
    simp only [additivePolyEval_sub_left, additivePolyEval_additiveComp, Pi.sub_apply]
  rw [h1]
  refine eq_one_of_eq hadd ?_
  rw [← hf, ← hf', ← additivePolyEval_additiveComp, ← additivePolyEval_additiveComp, e]

/-- For two parametrizations of the same map, a character `χ` composed with `Q` vanishes exactly
when it vanishes composed with `Q'`, and otherwise the degrees satisfy
`deg (χ ∘ Q) + deg P' = deg (χ ∘ Q') + deg P`. -/
theorem natDegree_sum_additiveComp_add_eq (χ : ι → κ[X]) :
    (∑ l, additiveComp p (χ l) (Q l) = 0 ↔ ∑ l, additiveComp p (χ l) (Q' l) = 0) ∧
      (∑ l, additiveComp p (χ l) (Q l) ≠ 0 →
        (∑ l, additiveComp p (χ l) (Q l)).natDegree + P'.natDegree =
          (∑ l, additiveComp p (χ l) (Q' l)).natDegree + P.natDegree) := by
  obtain ⟨U, U', hU, hU', e, eQ⟩ := exists_additiveComp_eq_of_param p hadd hN hP hP' hf hf'
  have key : additiveComp p (∑ l, additiveComp p (χ l) (Q l)) U =
      additiveComp p (∑ l, additiveComp p (χ l) (Q' l)) U' := by
    simp only [additiveComp_sum_left, additiveComp_assoc, eQ]
  have hz : ∀ {A V : κ[X]}, V ≠ 0 → additiveComp p A V = 0 → A = 0 := fun hV h =>
    by_contra fun hA => additiveComp_ne_zero p hA hV h
  refine ⟨⟨fun h => hz hU' (by rw [← key, h, additiveComp_zero_left]),
    fun h => hz hU (by rw [key, h, additiveComp_zero_left])⟩, fun h0 => ?_⟩
  have h0' : ∑ l, additiveComp p (χ l) (Q' l) ≠ 0 := fun h =>
    h0 (hz hU (by rw [key, h, additiveComp_zero_left]))
  have d1 := natDegree_additiveComp p h0 hU
  have d2 := natDegree_additiveComp p h0' hU'
  have d3 := natDegree_additiveComp p hP hU
  have d4 := natDegree_additiveComp p hP' hU'
  rw [key] at d1
  rw [e] at d3
  omega

omit hadd hN hP hP' hf hf'

/-- Parametrizations of each coordinate map `fa i` of `Θa` by `Θb` and of each coordinate map
`fb l` of `Θb` by `Θa`, with the degree of every `Q` at most the degree of its `P`, give an
invertible matrix of the coefficients of `Q i l` at the degree of `P i`. A vector `c ≠ 0` in its
kernel, with `c l₀ ≠ 0`, gives `c l₀ • (P' l₀ ∘ u) = ∑ i, (∑ l, c l • Q i l) ∘ R i` after the Ore
condition `Q' l₀ i ∘ u = P i ∘ R i`, and the coefficient at the degree of `P' l₀ ∘ u` is nonzero
on the left and zero on the right. -/
theorem det_topMatrix_ne_zero [DecidableEq ι] {Θa Θb : (ι → κ) → G}
    (ha : ∀ s t, Θa (s + t) = Θa s * Θa t) (hb : ∀ s t, Θb (s + t) = Θb s * Θb t)
    (hN : ∀ R : ι → κ[X], (∀ t, Θb (fun l => additivePolyEval p (R l) t) = 1) → R = 0)
    {fa fb : ι → κ → G} (sa : ∀ i s, Θa (Pi.single i s) = fa i s)
    (sb : ∀ l s, Θb (Pi.single l s) = fb l s)
    {P P' : ι → κ[X]} {Q Q' : ι → ι → κ[X]} (hP : ∀ i, P i ≠ 0) (hP' : ∀ l, P' l ≠ 0)
    (h1 : ∀ i t, fa i (additivePolyEval p (P i) t) = Θb fun l => additivePolyEval p (Q i l) t)
    (h2 : ∀ l t, fb l (additivePolyEval p (P' l) t) = Θa fun i => additivePolyEval p (Q' l i) t)
    (d1 : ∀ i l, (Q i l).natDegree ≤ (P i).natDegree)
    (d2 : ∀ l i, (Q' l i).natDegree ≤ (P' l).natDegree) :
    (Matrix.of fun i l => (Q i l).coeff (P i).natDegree).det ≠ 0 := by
  intro hdet
  obtain ⟨c, hc, hMc⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  obtain ⟨l₀, hl₀⟩ := Function.ne_iff.1 hc
  replace hl₀ : c l₀ ≠ 0 := hl₀
  obtain ⟨u, R, -, -, hu, hR⟩ := exists_additiveComp_eq_additiveComp_finite p (E := ⊤)
    (exists_pow_top p) (a := Q' l₀) (b := P) (fun _ _ => Subfield.mem_top _)
    (fun _ _ => Subfield.mem_top _) hP
  set V : ι → κ[X] := Pi.single l₀ (additiveComp p (P' l₀) u) with hV
  have hv : ∀ l, V l = ∑ i, additiveComp p (Q i l) (R i) := by
    refine fun l => sub_eq_zero.1 (congrFun (hN (fun l =>
      V l - ∑ i, additiveComp p (Q i l) (R i)) fun t => ?_) l)
    have e1 : (fun l => additivePolyEval p (V l - ∑ i, additiveComp p (Q i l) (R i)) t) =
        Pi.single l₀ (additivePolyEval p (P' l₀) (additivePolyEval p u t)) -
          ∑ i, fun l => additivePolyEval p (Q i l) (additivePolyEval p (R i) t) := by
      funext l
      rw [Pi.sub_apply, Finset.sum_apply, additivePolyEval_sub_left, additivePolyEval_sum_left,
        hV, additivePolyEval_single]
      simp only [additivePolyEval_additiveComp]
    rw [e1]
    refine eq_one_of_eq hb ?_
    rw [sb, h2]
    have e2 : (fun i => additivePolyEval p (Q' l₀ i) (additivePolyEval p u t)) =
        fun i => additivePolyEval p (P i) (additivePolyEval p (R i) t) := funext fun i => by
      rw [← additivePolyEval_additiveComp, ← additivePolyEval_additiveComp, hR i]
    rw [e2]
    exact eq_sum_of_single ha hb _ _ fun i => by rw [sa, h1]
  set W := (additiveComp p (P' l₀) u).natDegree with hWd
  have hW : ∀ i, R i ≠ 0 → (P i).natDegree + (R i).natDegree ≤ W := fun i hRi => by
    rw [← natDegree_additiveComp p (hP i) hRi, ← hR i, hWd,
      natDegree_additiveComp p (hP' l₀) hu]
    exact (natDegree_additiveComp_le p _ _).trans (by have := d2 l₀ i; omega)
  have hsum : c l₀ • additiveComp p (P' l₀) u =
      ∑ i, additiveComp p (∑ l, c l • Q i l) (R i) := by
    calc c l₀ • additiveComp p (P' l₀) u
        = ∑ l, c l • V l := by
          rw [Finset.sum_eq_single_of_mem l₀ (Finset.mem_univ _) fun l _ hl => by
            rw [hV, Pi.single_eq_of_ne hl, smul_zero], hV, Pi.single_eq_same]
      _ = ∑ l, ∑ i, c l • additiveComp p (Q i l) (R i) := by
          simp only [hv, Finset.smul_sum]
      _ = ∑ i, additiveComp p (∑ l, c l • Q i l) (R i) := by
          rw [Finset.sum_comm]
          simp only [additiveComp_sum_left, additiveComp_smul_left]
  have hS : ∀ i, (∑ l, c l • Q i l).coeff (P i).natDegree = 0 := fun i => by
    have := congrFun hMc i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at this
    rw [finsetSum_coeff, ← this]
    exact Finset.sum_congr rfl fun l _ => by rw [coeff_smul, smul_eq_mul, mul_comm]
  have hlt : ∀ i, (additiveComp p (∑ l, c l • Q i l) (R i)).coeff W = 0 := fun i => by
    by_cases hRi : R i = 0
    · rw [hRi, additiveComp_zero_right, coeff_zero]
    by_cases hSi : ∑ l, c l • Q i l = 0
    · rw [hSi, additiveComp_zero_left, coeff_zero]
    have hle : (∑ l, c l • Q i l).natDegree ≤ (P i).natDegree :=
      natDegree_sum_le_of_forall_le _ _ fun l _ => (natDegree_smul_le _ _).trans (d1 i l)
    have hne : (∑ l, c l • Q i l).natDegree ≠ (P i).natDegree := fun h =>
      hSi (leadingCoeff_eq_zero.1 (by rw [leadingCoeff, h, hS i]))
    refine coeff_eq_zero_of_natDegree_lt ((natDegree_additiveComp_le p _ _).trans_lt ?_)
    have := hW i hRi
    omega
  have hlead : (c l₀ • additiveComp p (P' l₀) u).coeff W ≠ 0 := by
    rw [coeff_smul, smul_eq_mul]
    exact mul_ne_zero hl₀ (leadingCoeff_ne_zero.2 (additiveComp_ne_zero p (hP' l₀) hu))
  exact hlead (by rw [hsum, finsetSum_coeff]; exact Finset.sum_eq_zero fun i _ => hlt i)

end Compare

end Singularity.Charts.Letter
