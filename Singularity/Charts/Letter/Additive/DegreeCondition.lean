/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.Additive.GenericFamily
import Singularity.Charts.Letter.Additive.TopRow

/-!
# The degree condition from a parametrized generic family

Statement C, issue #1435 (R1 block B3.3). Let `Θ` be a map from `Fin e → κ` to a group with
`Θ (s + t) = Θ s * Θ t` that commutes with the automorphisms of `κ` over `L` and whose kernel
consists of vectors algebraic over `L`. Let `α` be a family of `e` tuples generic over `L`, with
parametrizations `h (α i) (P i t) = Θ (Q i t)` whose coefficients lie in the closure of the entries
of `α`, with `deg Q i l ≤ deg P i` and an invertible matrix of the coefficients of the `Q i l` at
the degree of `P i`. Then `Θ` satisfies the degree condition `CharacterDegreeCondition`.

The proof moves `α` by an automorphism to a family whose first tuple is the given generic tuple
and whose other tuples are generic over everything in sight. A relation `a(s) + b(χ(z))` in the
closure then becomes a p-polynomial in a point `t` outside the closure, so it vanishes as a list,
and its top coefficient is a sum over the top row of the moved parametrization. This sum is not
zero, since otherwise the top row test of `Singularity/Charts/Letter/Additive/TopRow.lean` would
put a nonzero vector in the kernel of a conjugate of the invertible matrix.

* `characterDegreeCondition_of_param`: the degree condition.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

namespace Singularity.Charts.Letter

open Set Polynomial

universe u v w

section DegreeCondition

variable (p : ℕ) {κ : Type v} [Field κ] [IsAlgClosed κ] [hp : Fact p.Prime] [CharP κ p]
  {L : Type u} [Field L] [Algebra L κ] {G : Type w} [Group G] [MulDistribMulAction (κ ≃ₐ[L] κ) G]
  {N : ℕ} {u : MvPolynomial (Fin N) L} {h : (Fin N → κ) → κ → G}

/-- The degree condition from one parametrized generic family. Here `α` is a family of `e`
tuples generic over `L`, and `(P i, Q i)` parametrizes `h (α i)` by `Θ`, with coefficients in the
closure of all entries of `α`, `deg Q i l ≤ deg P i` and an invertible top matrix.

The kernel hypothesis `hker` cannot be dropped. Take `p` odd, `G = Multiplicative κ`, `N = 1`,
`h a s = a 0 * s`, `e = 2`, `Θ z = z 0 + z 1`, `P i = 1`, `Q 0 = (α 0 0, 0)` and
`Q 1 = (0, α 1 0)`, so that the top matrix has determinant `α 0 0 * α 1 0 ≠ 0`. For a tuple `β`
generic over `B`, the vector `z = (β 0 * s / 2, β 0 * s / 2)` has `Θ z = h β s`. The character
`χ = (1, -1)` vanishes at `z`, so `a = 0` and `b = 1` give a relation with `a = 0`. -/
theorem characterDegreeCondition_of_param
    (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ) (hu : IsWordFamily L u h)
    {e : ℕ} {Θ : (Fin e → κ) → G}
    (hadd : ∀ s t, Θ (s + t) = Θ s * Θ t)
    (hker : ∀ z, Θ z = 1 → ∀ l, IsAlgebraic L (z l))
    (hΘ : ∀ (σ : κ ≃ₐ[L] κ) z, σ • Θ z = Θ fun l => σ (z l))
    {α : Fin e → Fin N → κ} (hα : Words.IsGenericFamilyOver L ∅ α)
    {P : Fin e → κ[X]} {Q : Fin e → Fin e → κ[X]} (hP : ∀ i, P i ≠ 0)
    (hPc : ∀ i, CoeffsMem ((AlgebraicIndependent.matroid L κ).closure (⋃ i, range (α i))) (P i))
    (hQc : ∀ i l,
      CoeffsMem ((AlgebraicIndependent.matroid L κ).closure (⋃ i, range (α i))) (Q i l))
    (hPQ : ∀ i t, h (α i) (additivePolyEval p (P i) t) = Θ fun l => additivePolyEval p (Q i l) t)
    (hd : ∀ i l, (Q i l).natDegree ≤ (P i).natDegree)
    (hdet : (Matrix.of fun i l => (Q i l).coeff (P i).natDegree).det ≠ 0) :
    CharacterDegreeCondition p L h Θ := by
  set M := AlgebraicIndependent.matroid L κ with hM
  -- Moving a row by an automorphism moves its parametrization.
  have hrow : ∀ (φ : κ ≃ₐ[L] κ) i t, h (fun k => φ (α i k))
      (additivePolyEval p ((P i).map (φ : κ →+* κ)) t) =
        Θ fun l => additivePolyEval p ((Q i l).map (φ : κ →+* κ)) t := by
    intro φ i t
    obtain ⟨x, rfl⟩ := φ.surjective t
    have e1 : ∀ a : κ[X], additivePolyEval p (a.map (φ : κ →+* κ)) (φ x) =
        φ (additivePolyEval p a x) := fun a => additivePolyEval_map p (φ : κ →+* κ) a x
    simp only [e1]
    rw [← hu.smul_eq φ (α i) _ (aeval_ne_zero_of_isGenericTupleOver hu.ne_zero (hα.apply i)),
      hPQ, hΘ]
  have hN : ∀ R : Fin e → κ[X], (∀ t, Θ (fun l => additivePolyEval p (R l) t) = 1) → R = 0 :=
    fun R hR => eq_zero_of_forall_eq_one_of_mem_closure p hinf (M.isRkFinite_of_finite
      finite_empty) (fun z hz l => Dimension.mem_closure_algebraicMatroid_iff.2
        ((hker z hz l).extendScalars (algebraMap L _).injective)) hR
  -- The top row test for two moved rows with the same moved tuple.
  have hK : ∀ (φ φ' : κ ≃ₐ[L] κ) (i i' : Fin e), (∀ k, φ (α i k) = φ' (α i' k)) →
      ∀ (c : Fin e → κ) (D : ℕ),
        (∑ l, c l * φ ((Q i l).coeff (P i).natDegree) ^ p ^ D = 0 ↔
          ∑ l, c l * φ' ((Q i' l).coeff (P i').natDegree) ^ p ^ D = 0) := by
    intro φ φ' i i' hφ c D
    have h2 : ∀ t, h (fun k => φ (α i k)) (additivePolyEval p ((P i').map (φ' : κ →+* κ)) t) =
        Θ fun l => additivePolyEval p ((Q i' l).map (φ' : κ →+* κ)) t := fun t => by
      rw [show (fun k => φ (α i k)) = fun k => φ' (α i' k) from funext hφ]
      exact hrow φ' i' t
    have := sum_topRow_pow_eq_zero_iff p (hadd := hadd) (hN := hN)
      (Q := fun l => (Q i l).map (φ : κ →+* κ)) (Q' := fun l => (Q i' l).map (φ' : κ →+* κ))
      (hP := Polynomial.map_ne_zero (hP i)) (hP' := Polynomial.map_ne_zero (hP i'))
      (hf := hrow φ i) (hf' := h2)
      (hd := fun l => by rw [natDegree_map, natDegree_map]; exact hd i l)
      (hd' := fun l => by rw [natDegree_map, natDegree_map]; exact hd i' l) c D
    simp only [coeff_map, natDegree_map] at this
    exact this
  intro B hB χ hχ χc αs hαs B' hB' s z hz hs a b ha hb hb0 hrel
  subst hB'
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 :=
    ⟨e - 1, by have : e ≠ 0 := (by rintro rfl; exact hχ (funext fun l => l.elim0)); omega⟩
  obtain ⟨l0, hl0⟩ := Function.ne_iff.1 hχ
  -- (i) The other rows: a family generic over `B`, `αs` and `s`, and the closure `E` of all.
  have hs1 : Words.IsGenericTupleOver L (B ∪ range αs) fun _ : Unit => s :=
    Words.isGenericTupleOver_iff.2 ⟨fun _ _ _ => rfl, fun _ => by simpa using hs⟩
  obtain ⟨γ', hγ'⟩ := Words.exists_isGenericFamilyOver_of_not_isRkFinite hinf
    ((hB.2.union (M.isRkFinite_of_finite (finite_range αs))).union
      (M.isRkFinite_of_finite (finite_range fun _ : Unit => s))) (Fin e') N
  set X0 := B ∪ range αs ∪ range fun x : Fin e' × Fin N => γ' x.1 x.2 with hX0
  have hsE' : s ∉ M.closure X0 := by
    have := (Words.isGenericTupleOver_iff.1 (hs1.exchange hγ')).2 ()
    simpa using this
  set E : Subfield κ := (Dimension.closureField L X0).toSubfield with hEdef
  have hE : (E : Set κ) = M.closure X0 := Dimension.coe_closureField X0
  have hEf : M.IsFlat (E : Set κ) := by rw [hE]; exact M.isFlat_closure _
  have hsub : ∀ {x}, x ∈ M.closure X0 → x ∈ E := fun hx => by rwa [← SetLike.mem_coe, hE]
  have hBE : ∀ x ∈ B, x ∈ E := fun x hx =>
    hsub (M.subset_closure X0 (subset_univ _) (Or.inl (Or.inl hx)))
  have hB'E : ∀ x ∈ M.closure (B ∪ range αs), x ∈ E := fun x hx =>
    hsub (M.closure_subset_closure subset_union_left hx)
  have hcl0 : ∀ x, IsAlgebraic L x → x ∈ E := fun x hx =>
    hsub (M.closure_subset_closure (empty_subset _)
      (Dimension.mem_closure_algebraicMatroid_iff.2 (hx.extendScalars (algebraMap L _).injective)))
  have hev : ∀ a : κ[X], CoeffsMem (E : Set κ) a → ∀ x ∈ E, additivePolyEval p a x ∈ E :=
    fun a ha x hx => sum_mem fun n _ => mul_mem (ha n) (pow_mem hx _)
  have hγ : Words.IsGenericFamilyOver L B (Fin.cons αs γ' : Fin (e' + 1) → Fin N → κ) :=
    Words.isGenericFamilyOver_succ_iff.2 ⟨by rw [Fin.cons_zero]; exact hαs, by
      simp only [Fin.cons_zero, Fin.cons_succ]
      exact hγ'.mono subset_union_left⟩
  obtain ⟨τ, -, hτ⟩ := hα.exists_algEquiv_map_eq (hγ.mono (empty_subset B))
  have hτE : ∀ x ∈ M.closure (⋃ i, range (α i)), τ x ∈ E := fun x hx => by
    have h1 : τ x ∈ M.closure (τ '' ⋃ i, range (α i)) := by
      rw [Dimension.closure_image_algEquiv]
      exact mem_image_of_mem τ hx
    refine hsub (M.closure_subset_closure ?_ h1)
    rintro _ ⟨y, hy, rfl⟩
    simp only [mem_iUnion, mem_range] at hy
    obtain ⟨i, k, rfl⟩ := hy
    rw [hτ]
    induction i using Fin.cases with
    | zero => rw [Fin.cons_zero]; exact Or.inl (Or.inr ⟨k, rfl⟩)
    | succ j => rw [Fin.cons_succ]; exact Or.inr ⟨(j, k), rfl⟩
  -- The moved first row parametrizes `h αs`.
  obtain ⟨Ps, hPs⟩ : ∃ Ps : κ[X], Ps = (P 0).map (τ : κ →+* κ) := ⟨_, rfl⟩
  obtain ⟨Qs, hQs⟩ : ∃ Qs : Fin (e' + 1) → κ[X], ∀ l, Qs l = (Q 0 l).map (τ : κ →+* κ) :=
    ⟨_, fun _ => rfl⟩
  have hPs0 : Ps ≠ 0 := by rw [hPs]; exact Polynomial.map_ne_zero (hP 0)
  have hPsc : CoeffsMem (E : Set κ) Ps := fun n => by rw [hPs, coeff_map]; exact hτE _ (hPc 0 n)
  have hQsc : ∀ l, CoeffsMem (E : Set κ) (Qs l) := fun l n => by
    rw [hQs, coeff_map]; exact hτE _ (hQc 0 l n)
  have hdQs : ∀ l, (Qs l).natDegree ≤ Ps.natDegree := fun l => by
    rw [hQs, hPs, natDegree_map, natDegree_map]; exact hd 0 l
  have hrs : ∀ t, h αs (additivePolyEval p Ps t) = Θ fun l => additivePolyEval p (Qs l) t := by
    intro t
    have := hrow τ 0 t
    rw [show (fun k => τ (α 0 k)) = αs from funext fun k => by rw [hτ, Fin.cons_zero]] at this
    simp only [hPs, hQs]
    exact this
  -- (ii) A point `t` over `s`, outside `E`.
  obtain ⟨t, rfl⟩ := additivePolyEval_surjective p hPs0 s
  have htE : t ∉ E := fun ht => hsE' (by rw [← hE]; exact hev _ hPsc _ ht)
  have hw1 : Θ (z - fun l => additivePolyEval p (Qs l) t) = 1 := by
    have := hadd (z - fun l => additivePolyEval p (Qs l) t) fun l => additivePolyEval p (Qs l) t
    rw [sub_add_cancel, hz, hrs] at this
    exact mul_eq_right.1 this.symm
  have hwE : ∀ l, (z - fun l => additivePolyEval p (Qs l) t) l ∈ E := fun l =>
    hcl0 _ (hker _ hw1 l)
  -- (iii) The relation becomes a p-polynomial in `t`, so it vanishes as a list.
  obtain ⟨R, hR⟩ : ∃ R : κ[X], R = ∑ l, additiveComp p (χ l) (Qs l) := ⟨_, rfl⟩
  have hχz : characterEval p χ z = characterEval p χ (z - fun l => additivePolyEval p (Qs l) t) +
      additivePolyEval p R t := by
    have e2 : characterEval p χ (fun l => additivePolyEval p (Qs l) t) =
        additivePolyEval p R t := by
      rw [hR, additivePolyEval_sum_left]
      simp only [additivePolyEval_additiveComp]
      rfl
    rw [← e2, ← characterEval_add_right, sub_add_cancel]
  have hcw : characterEval p χ (z - fun l => additivePolyEval p (Qs l) t) ∈ E := by
    unfold characterEval
    exact sum_mem fun l _ => hev _ (fun n => hBE _ (χc l n)) _ (hwE l)
  have hRc : CoeffsMem (E : Set κ) R := fun n => by
    rw [hR, finsetSum_coeff]
    exact sum_mem fun l _ => CoeffsMem.additiveComp p (fun m => hBE _ (χc l m)) (hQsc l) n
  have ha' : CoeffsMem (E : Set κ) a := fun n => hB'E _ (ha n)
  have hb' : CoeffsMem (E : Set κ) b := fun n => hB'E _ (hb n)
  have hY : additivePolyEval p (additiveComp p a Ps + additiveComp p b R) t ∈ E := by
    have h1 := E.sub_mem (hB'E _ hrel) (hev b hb' _ hcw)
    convert h1 using 1
    rw [additivePolyEval_add_left, additivePolyEval_additiveComp, additivePolyEval_additiveComp,
      hχz, additivePolyEval_add_right]
    ring
  have hY0 : additiveComp p a Ps + additiveComp p b R = 0 := by
    by_contra hne
    exact htE (mem_of_additivePolyEval_mem p hEf hne
      ((CoeffsMem.additiveComp p ha' hPsc).add (CoeffsMem.additiveComp p hb' hRc)) hY)
  -- (iv) The top coefficients `c` of `χ` and the top row test.
  set D := characterDegree χ with hDdef
  have hχD : ∀ l, (χ l).natDegree ≤ D := fun l =>
    Finset.le_sup (f := fun l => (χ l).natDegree) (Finset.mem_univ l)
  obtain ⟨c, hcl⟩ : ∃ c : Fin (e' + 1) → κ, ∀ l, c l = (χ l).coeff D := ⟨_, fun _ => rfl⟩
  have hcne : c ≠ 0 := by
    obtain ⟨l1, -, hl1⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      fun l => (χ l).natDegree
    have hD : D = (χ l1).natDegree := hl1
    intro h0
    by_cases h1 : χ l1 = 0
    · have : (χ l0).natDegree ≤ D := hχD l0
      rw [hD, h1, natDegree_zero] at this
      refine leadingCoeff_ne_zero.2 hl0 ?_
      rw [leadingCoeff, show (χ l0).natDegree = D by rw [hD, h1, natDegree_zero]; omega, ← hcl,
        h0, Pi.zero_apply]
    · exact leadingCoeff_ne_zero.2 h1 (by rw [leadingCoeff, ← hD, ← hcl, h0, Pi.zero_apply])
  have hS : ∑ l, c l * τ ((Q 0 l).coeff (P 0).natDegree) ^ p ^ D ≠ 0 := by
    intro hS0
    obtain ⟨β, hβ⟩ := Words.exists_isGenericFamilyOver_of_not_isRkFinite hinf hB.2 (Fin (e' + 1)) N
    obtain ⟨σ, -, hσ⟩ := hα.exists_algEquiv_map_eq (hβ.mono (empty_subset B))
    have hrowσ : ∀ i, ∑ l, c l * σ ((Q i l).coeff (P i).natDegree) ^ p ^ D = 0 := by
      intro i
      obtain ⟨ρ, hρB, hρ⟩ := hαs.exists_algEquiv_map_eq (hβ.apply i)
      refine (hK (τ.trans ρ) σ 0 i (fun k => ?_) c D).1 ?_
      · rw [AlgEquiv.trans_apply, hτ, Fin.cons_zero, hρ, hσ]
      · have h2 := congrArg ρ hS0
        rw [_root_.map_sum, _root_.map_zero] at h2
        refine Eq.trans (Finset.sum_congr rfl fun l _ => ?_) h2
        rw [_root_.map_mul, _root_.map_pow, AlgEquiv.trans_apply,
          hρB (c l) (M.subset_closure B (subset_univ _) (by rw [hcl]; exact χc l D))]
    have e1 := RingHom.map_det (σ : κ →+* κ) (Matrix.of fun i l => (Q i l).coeff (P i).natDegree)
    have hA : (Matrix.of fun i l => σ ((Q i l).coeff (P i).natDegree)).det ≠ 0 := fun h0 =>
      hdet (σ.injective (by rw [_root_.map_zero]; exact e1.trans h0))
    refine hA (pow_eq_zero_iff (pow_ne_zero D hp.out.ne_zero) |>.1 ?_)
    rw [← det_of_pow_pow p]
    refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨c, hcne, funext fun i => ?_⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    calc _ = ∑ l, c l * σ ((Q i l).coeff (P i).natDegree) ^ p ^ D :=
          Finset.sum_congr rfl fun l _ => mul_comm _ _
      _ = 0 := hrowσ i
  -- (v) The top coefficient of `R` is the sum above, so the degrees match.
  have hRcoeff : R.coeff (D + Ps.natDegree) =
      ∑ l, c l * τ ((Q 0 l).coeff (P 0).natDegree) ^ p ^ D := by
    rw [hR, finsetSum_coeff]
    refine Finset.sum_congr rfl fun l _ => ?_
    set r := χ l - monomial D (c l) with hr
    have hz0 : (additiveComp p r (Qs l)).coeff (D + Ps.natDegree) = 0 := by
      by_cases h0 : r = 0
      · rw [h0, additiveComp_zero_left, coeff_zero]
      refine coeff_eq_zero_of_natDegree_lt ((natDegree_additiveComp_le p _ _).trans_lt ?_)
      have h1 : r.natDegree ≤ D := by
        rw [hr]; exact (natDegree_sub_le _ _).trans (max_le (hχD l) (natDegree_monomial_le (c l)))
      have h2 : r.natDegree ≠ D := fun h2 => h0 (leadingCoeff_eq_zero.1 (by
        rw [leadingCoeff, h2, hr, coeff_sub, coeff_monomial_same, hcl, sub_self]))
      have := hdQs l
      omega
    rw [show χ l = monomial D (c l) + r by rw [hr]; ring, additiveComp_add_left, coeff_add,
      coeff_additiveComp_monomial_add, hz0, add_zero, hQs, hPs, coeff_map, natDegree_map]
    rfl
  have hRne : R ≠ 0 := fun h0 => hS (by rw [← hRcoeff, h0, coeff_zero])
  have hRdeg : R.natDegree = D + Ps.natDegree := natDegree_eq_of_le_of_coeff_ne_zero
    (by
      rw [hR]
      exact natDegree_sum_le_of_forall_le _ _ fun l _ =>
        (natDegree_additiveComp_le p _ _).trans (add_le_add (hχD l) (hdQs l)))
    (by rw [hRcoeff]; exact hS)
  have hneg : additiveComp p a Ps = -additiveComp p b R := eq_neg_of_add_eq_zero_left hY0
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [additiveComp_zero_left, zero_eq_neg] at hneg
    exact additiveComp_ne_zero p hb0 hRne hneg
  refine ⟨ha0, ?_⟩
  have d1 := natDegree_additiveComp p ha0 hPs0
  rw [hneg, natDegree_neg, natDegree_additiveComp p hb0 hRne, hRdeg] at d1
  omega

end DegreeCondition

end Singularity.Charts.Letter
