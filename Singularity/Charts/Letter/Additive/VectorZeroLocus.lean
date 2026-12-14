/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.Additive.Elementary

/-!
# A connected vector subgroup is the zero locus of its characters

Statement C, issue #1435 (R1 block B3.3). Over an algebraically closed field `κ` of
characteristic `p` and of infinite rank over `L`, a connected subgroup `C` of the vectors
`Multiplicative (ι → κ)` contains every vector at which all characters vanishing on `C` vanish.

The proof is by induction on a finite set `s` of coordinates outside which `C` vanishes. Write `C`
as the orbit subgroup over a flat `A` of finite rank, let `z` be a vector at which the characters
of `C` vanish, let `B` be the closure of `A` and the coordinates of `z`, and take `x` in `C` generic
over `B`. If the coordinates of `x` in `s` are algebraically independent over `B`, so are those of
`x * z`, and an automorphism fixing `B` carries `x` to `x * z`, so `z` lies in `C`. Otherwise a
relation among them gives a nonzero character in the coordinates of `s` vanishing on `C`. Elementary
maps, which add a p-polynomial in one coordinate to another, carry `C` to a connected subgroup and
lower the sum of the degrees of the character, until the character lives on a single coordinate
`i`. That coordinate then vanishes on the image of `C`, and induction applies to `s` without `i`.

* `characterSize`: the sum over the nonzero coordinates of a character of the degree plus one.
* `characterEval_toAdd_additivePolyMatrixHom`: a character after a matrix of p-polynomials.
* `mem_of_characterEval_eq_zero_of_forall_ssubset`: the reduction by elementary maps.
* `mem_of_forall_characterEval_eq_zero_of_support` and `mem_iff_forall_characterEval_eq_zero`:
  the zero locus.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

namespace Singularity.Charts.Letter

open Set Polynomial Dimension

universe u v w w'

open Classical in
/-- The size of a character: the sum over its nonzero coordinates of the degree plus one. -/
noncomputable def characterSize {κ : Type v} [Field κ] {ι : Type w} [Fintype ι]
    (χ : ι → κ[X]) : ℕ :=
  ∑ i, if χ i = 0 then 0 else (χ i).natDegree + 1

section ZeroLocus

variable {L : Type u} {κ : Type v} [Field L] [Field κ] [Algebra L κ] [IsAlgClosed κ] (p : ℕ)
  [Fact p.Prime] [CharP κ p] {ι : Type w} [Fintype ι]

omit [IsAlgClosed κ] in
/-- A character after the homomorphism of a matrix of p-polynomials, as a character. -/
theorem characterEval_toAdd_additivePolyMatrixHom {ι' : Type w'} [Fintype ι'] (χ : ι' → κ[X])
    (Φ : ι' → ι → κ[X]) (z : Multiplicative (ι → κ)) :
    characterEval p χ (Multiplicative.toAdd (additivePolyMatrixHom p Φ z)) =
      characterEval p (fun i => ∑ j, additiveComp p (χ j) (Φ j i)) (Multiplicative.toAdd z) :=
  characterEval_additivePolyMatrixAddHom p χ Φ _

variable [DecidableEq ι]

/-- The reduction step: given the result for every proper subset of `s`, a nonzero character
supported in `s` that vanishes on a connected subgroup `C` supported in `s` shows that `C`
contains every vector at which the characters of `C` vanish. -/
theorem mem_of_characterEval_eq_zero_of_forall_ssubset
    (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ) {s : Finset ι}
    (ih : ∀ t ⊂ s, ∀ C : Subgroup (Multiplicative (ι → κ)),
      IsConnectedSubgroup (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) C →
      (∀ c ∈ C, ∀ k ∉ t, Multiplicative.toAdd c k = 0) → ∀ z : Multiplicative (ι → κ),
      (∀ χ : ι → κ[X], (∀ c ∈ C, characterEval p χ (Multiplicative.toAdd c) = 0) →
        characterEval p χ (Multiplicative.toAdd z) = 0) → z ∈ C)
    (n : ℕ) : ∀ χ : ι → κ[X], characterSize χ = n → χ ≠ 0 → (∀ k, χ k ≠ 0 → k ∈ s) →
      ∀ C : Subgroup (Multiplicative (ι → κ)),
      IsConnectedSubgroup (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) C →
      (∀ c ∈ C, ∀ k ∉ s, Multiplicative.toAdd c k = 0) →
      (∀ c ∈ C, characterEval p χ (Multiplicative.toAdd c) = 0) → ∀ z : Multiplicative (ι → κ),
      (∀ θ : ι → κ[X], (∀ c ∈ C, characterEval p θ (Multiplicative.toAdd c) = 0) →
        characterEval p θ (Multiplicative.toAdd z) = 0) → z ∈ C := by
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
  classical
  intro χ hn hχ hχs C hC hCs hχC z hz
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.1 hχ
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun k => χ k ≠ 0)
    (fun k => (χ k).natDegree) ⟨k₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hk₀⟩⟩
  have hi0 : χ i ≠ 0 := (Finset.mem_filter.1 hi).2
  have his : i ∈ s := hχs i hi0
  by_cases hsingle : ∀ j, j ≠ i → χ j = 0
  · have hval : ∀ w : ι → κ, characterEval p χ w = additivePolyEval p (χ i) (w i) := fun w =>
      Finset.sum_eq_single i (fun j _ hj => by rw [hsingle j hj, additivePolyEval_zero_left])
        fun h => absurd (Finset.mem_univ i) h
    have h0 := toAdd_eq_zero_of_additivePolyEval_eq_zero p hinf hC hi0 fun c hc =>
      (hval _).symm.trans (hχC c hc)
    refine ih (s.erase i) (Finset.erase_ssubset his) C hC (fun c hc k hk => ?_) z hz
    by_cases hki : k = i
    · rw [hki]
      exact h0 c hc
    · exact hCs c hc k fun hks => hk (Finset.mem_erase.2 ⟨hki, hks⟩)
  push Not at hsingle
  obtain ⟨j, hji, hj0⟩ := hsingle
  have hle : (χ i).natDegree ≤ (χ j).natDegree :=
    hmin j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj0⟩)
  obtain ⟨q, r, hqr, hr⟩ := exists_eq_additiveComp_add p hi0 (χ j)
  have hneg : additiveComp p (χ i) (-q) = -additiveComp p (χ i) q :=
    eq_neg_of_add_eq_zero_left (by
      rw [← additiveComp_add_right, neg_add_cancel, additiveComp_zero_right])
  set ψ : ι → κ[X] := χ + Pi.single j (additiveComp p (χ i) (-q)) with hψdef
  have hψk : ∀ k, k ≠ j → ψ k = χ k := fun k hk => by
    rw [hψdef, Pi.add_apply, Pi.single_eq_of_ne hk, add_zero]
  have hψi : ψ i = χ i := hψk i hji.symm
  have hψj : ψ j = r := by
    rw [hψdef, Pi.add_apply, Pi.single_eq_same, hneg, hqr]
    ring
  have hEψ : ∀ c, characterEval p ψ
      (Multiplicative.toAdd (additivePolyMatrixHom p (elementaryMatrix i j q) c)) =
        characterEval p χ (Multiplicative.toAdd c) := fun c => by
    rw [characterEval_additivePolyMatrixHom_elementaryMatrix, hψi, hψdef, add_assoc,
      ← Pi.single_add, hneg, neg_add_cancel, Pi.single_zero, add_zero]
  have hjlt : (if ψ j = 0 then 0 else (ψ j).natDegree + 1) <
      if χ j = 0 then 0 else (χ j).natDegree + 1 := by
    rw [hψj, show (if χ j = 0 then 0 else (χ j).natDegree + 1) = (χ j).natDegree + 1 by
      simp [hj0]]
    by_cases hr0 : r = 0
    · simp [hr0]
    · have := natDegree_lt_natDegree hr0 hr
      rw [show (if r = 0 then 0 else r.natDegree + 1) = r.natDegree + 1 by simp [hr0]]
      omega
  have hsize : characterSize ψ < n := by
    rw [← hn]
    refine Finset.sum_lt_sum (fun k _ => ?_) ⟨j, Finset.mem_univ _, hjlt⟩
    by_cases hkj : k = j
    · rw [hkj]
      exact hjlt.le
    · rw [hψk k hkj]
  have hψ0 : ψ ≠ 0 := fun h => hi0 (by rw [← hψi, h, Pi.zero_apply])
  have hψs : ∀ k, ψ k ≠ 0 → k ∈ s := fun k hk => by
    by_cases hkj : k = j
    · rw [hkj]
      exact hχs _ hj0
    · rw [hψk k hkj] at hk
      exact hχs k hk
  have hC' := isConnectedSubgroup_map_additivePolyMatrixHom p hinf hC (elementaryMatrix i j q)
  have hC's : ∀ c ∈ C.map (additivePolyMatrixHom p (elementaryMatrix i j q)), ∀ k ∉ s,
      Multiplicative.toAdd c k = 0 := fun c' hc' k hk => by
    obtain ⟨c, hc, rfl⟩ := Subgroup.mem_map.1 hc'
    have hki : k ≠ i := fun h => hk (h ▸ his)
    rw [toAdd_additivePolyMatrixHom_elementaryMatrix, Pi.add_apply, Pi.single_eq_of_ne hki,
      add_zero]
    exact hCs c hc k hk
  have hψC : ∀ c ∈ C.map (additivePolyMatrixHom p (elementaryMatrix i j q)),
      characterEval p ψ (Multiplicative.toAdd c) = 0 := fun c' hc' => by
    obtain ⟨c, hc, rfl⟩ := Subgroup.mem_map.1 hc'
    rw [hEψ]
    exact hχC c hc
  have hz' : ∀ θ : ι → κ[X],
      (∀ c ∈ C.map (additivePolyMatrixHom p (elementaryMatrix i j q)),
        characterEval p θ (Multiplicative.toAdd c) = 0) →
      characterEval p θ
        (Multiplicative.toAdd (additivePolyMatrixHom p (elementaryMatrix i j q) z)) = 0 :=
    fun θ hθ => by
      rw [characterEval_toAdd_additivePolyMatrixHom]
      exact hz _ fun c hc => (characterEval_toAdd_additivePolyMatrixHom p θ _ c).symm.trans
        (hθ _ (Subgroup.mem_map_of_mem _ hc))
  obtain ⟨c, hc, hcz⟩ := Subgroup.mem_map.1
    (ihn _ hsize ψ rfl hψ0 hψs _ hC' hC's hψC _ hz')
  rwa [additivePolyMatrixHom_elementaryMatrix_injective p hji.symm q hcz] at hc

/-- A connected subgroup of vectors vanishing outside a finite set `s` of coordinates contains
every vector at which all of its characters vanish. -/
theorem mem_of_forall_characterEval_eq_zero_of_support
    (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ) (s : Finset ι) :
    ∀ C : Subgroup (Multiplicative (ι → κ)),
      IsConnectedSubgroup (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) C →
      (∀ c ∈ C, ∀ k ∉ s, Multiplicative.toAdd c k = 0) → ∀ z : Multiplicative (ι → κ),
      (∀ χ : ι → κ[X], (∀ c ∈ C, characterEval p χ (Multiplicative.toAdd c) = 0) →
        characterEval p χ (Multiplicative.toAdd z) = 0) → z ∈ C := by
  induction s using Finset.strongInduction with
  | H s ih =>
  intro C hC hCs z hz
  have hG := isHomogeneousAction_algebraicMatroid hinf
  have hF := hasBoundedSupport_pi (L := L) (κ := κ) (ι := ι)
  have e1 : ∀ k (w : ι → κ), characterEval p (Pi.single k 1) w = w k := fun k w => by
    rw [characterEval_single_left, additivePolyEval_one]
  have hzs : ∀ k ∉ s, Multiplicative.toAdd z k = 0 := fun k hk =>
    (e1 k _).symm.trans (hz _ fun c hc => (e1 k _).trans (hCs c hc k hk))
  obtain ⟨A, g, hA, rfl⟩ := hC
  set B := (AlgebraicIndependent.matroid L κ).closure (A ∪ range (Multiplicative.toAdd z))
    with hBdef
  have hB : IsFinFlat (AlgebraicIndependent.matroid L κ) B :=
    isFinFlat_closure (hA.2.union
      ((AlgebraicIndependent.matroid L κ).isRkFinite_of_finite (finite_range _)))
  have hAB : A ⊆ B := (AlgebraicIndependent.matroid L κ).subset_closure_of_subset'
    subset_union_left (hG.subset_ground _)
  have hzB : ∀ k, Multiplicative.toAdd z k ∈ B := fun k =>
    (AlgebraicIndependent.matroid L κ).subset_closure_of_subset' subset_union_right
      (hG.subset_ground _) (mem_range_self k)
  obtain ⟨x, hx⟩ := exists_isGenericOver_orbitSubgroup hG hF hA hB hAB g
  have hxs : ∀ k ∉ s, Multiplicative.toAdd x k = 0 := hCs x hx.1
  by_cases hind : Words.IsGenericTupleOver L B fun k : s => Multiplicative.toAdd x k
  · have hb : Words.IsGenericTupleOver L B fun k : s => Multiplicative.toAdd x k +
        algebraMap (IntermediateField.adjoin L B) κ
          ⟨Multiplicative.toAdd z k, IntermediateField.subset_adjoin L B (hzB k)⟩ :=
      algebraicIndependent_add_algebraMap hind _
    obtain ⟨τ, hτ, hτab⟩ := hind.exists_algEquiv_map_eq hb
    have hτA : τ ∈ fixingSubgroup (κ ≃ₐ[L] κ) A :=
      (mem_fixingSubgroup_iff (κ ≃ₐ[L] κ)).2 fun c hc =>
        hτ c ((AlgebraicIndependent.matroid L κ).subset_closure B (hG.subset_ground _) (hAB hc))
    have hsmul : τ • x = x * z := multiplicativePi_ext fun k => by
      rw [toAdd_algEquiv_smul, toAdd_mul, Pi.add_apply]
      by_cases hk : k ∈ s
      · exact hτab ⟨k, hk⟩
      · rw [hxs k hk, hzs k hk, map_zero, add_zero]
    have h1 := smul_mem_orbitSubgroup hτA hx.1
    rw [hsmul] at h1
    simpa using mul_mem (inv_mem hx.1) h1
  rw [Words.IsGenericTupleOver, algebraicIndependent_iff] at hind
  push Not at hind
  obtain ⟨P, hP, hP0⟩ := hind
  have hP'0 : MvPolynomial.map (algebraMap (IntermediateField.adjoin L B) κ) P ≠ 0 := fun h =>
    hP0 (MvPolynomial.map_injective (f := algebraMap (IntermediateField.adjoin L B) κ)
      (algebraMap (IntermediateField.adjoin L B) κ).injective (by rw [h, map_zero]))
  have hP'B : ∀ m,
      (MvPolynomial.map (algebraMap (IntermediateField.adjoin L B) κ) P).coeff m ∈ B :=
    fun m => by
      rw [MvPolynomial.coeff_map]
      exact hB.1.closure.subset (Words.coe_adjoin_subset_closure (F := L) B (P.coeff m).2)
  have hP' : MvPolynomial.eval (fun k : s => Multiplicative.toAdd x k)
      (MvPolynomial.map (algebraMap (IntermediateField.adjoin L B) κ) P) = 0 := by
    rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def]
    exact hP
  obtain ⟨χ, hχ0, hχC⟩ := exists_characterEval_eq_zero_of_eval_eq_zero p hinf hA hB hAB hx
    (fun k : s => (k : ι)) hP'0 hP'B hP'
  set χ' : ι → κ[X] := fun k => if h : k ∈ s then χ ⟨k, h⟩ else 0 with hχ'def
  have hext : ∀ w : ι → κ, characterEval p χ' w = characterEval p χ fun k : s => w k := fun w => by
    unfold characterEval
    rw [← Finset.sum_subset (Finset.subset_univ s)
      (f := fun k => additivePolyEval p (χ' k) (w k)) fun k _ hk => by
        simp [hχ'def, hk], ← Finset.sum_coe_sort s]
    exact Finset.sum_congr rfl fun k _ => by simp [hχ'def, k.2]
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.1 hχ0
  have hχ'0 : χ' ≠ 0 := fun h => hk₀ (by
    have := congrFun h k₀
    simpa [hχ'def, k₀.2] using this)
  have hχ's : ∀ k, χ' k ≠ 0 → k ∈ s := fun k hk => by
    by_contra hks
    exact hk ((by simp [hχ'def, hks]) : χ' k = 0)
  exact mem_of_characterEval_eq_zero_of_forall_ssubset p hinf ih _ χ' rfl hχ'0 hχ's _
    ⟨A, g, hA, rfl⟩ hCs (fun c hc => (hext _).trans (hχC c hc)) z hz

/-- Over an algebraically closed field of characteristic `p` and infinite rank over `L`, a
connected subgroup of vectors is the common zero locus of the characters vanishing on it. -/
theorem mem_iff_forall_characterEval_eq_zero
    (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ)
    {C : Subgroup (Multiplicative (ι → κ))}
    (hC : IsConnectedSubgroup (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) C)
    (z : Multiplicative (ι → κ)) :
    z ∈ C ↔ ∀ χ : ι → κ[X], (∀ c ∈ C, characterEval p χ (Multiplicative.toAdd c) = 0) →
      characterEval p χ (Multiplicative.toAdd z) = 0 :=
  ⟨fun hz _ hχ => hχ z hz, fun hz => mem_of_forall_characterEval_eq_zero_of_support p hinf
    Finset.univ C hC (fun _ _ k hk => absurd (Finset.mem_univ k) hk) z hz⟩

end ZeroLocus

end Singularity.Charts.Letter
