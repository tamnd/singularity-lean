/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Data.Finsupp.MonomialOrder.DegLex
import Mathlib.FieldTheory.Fixed
import Mathlib.RingTheory.MvPolynomial.Groebner
import Singularity.Charts.Letter.PushClauses

/-!
# Finiteness of the twist fiber

Block B4.5c of round R1 of Statement C (issue #1435) bounds the Gauss fiber by a finite maximum.
This file proves the finiteness: over a fixed first block, the zero set of a top-normalized twist
system in the second block is finite.

The general statement is about a field `F` and polynomials `X_i ^ q + g_i` in `e` variables with
`deg g_i < q`. In the deg-lexicographic order the leading term of `X_i ^ q + g_i` is `X_i ^ q`, so
division by these polynomials shows that the monomials with all exponents below `q` span the
quotient ring. The quotient is then finite-dimensional, every zero gives an algebra map from the
quotient to `F`, and there are finitely many of those.

## Main statements

* `Letter.finite_zeroSet_of_monic`: the zero set of `X_i ^ q + g_i` with `deg g_i < q` is finite.
* `Letter.finite_twistFiber`: for `1 < p`, a coefficient family whose second block is the identity
  in the top `p`-degree, and a fixed first block `s₀`, the zero set of the twist system in the
  second block is finite.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPolynomial MonomialOrder

namespace Singularity.Charts.Letter

/-- Over a field, the common zero set of `X_i ^ q + g_i` for `i < e` is finite when every `g_i`
has total degree less than `q`. -/
theorem finite_zeroSet_of_monic {F : Type*} [Field F] {e q : ℕ}
    (g : Fin e → MvPolynomial (Fin e) F) (hg : ∀ i, (g i).totalDegree < q) :
    {x : Fin e → F | ∀ i, eval x (X i ^ q + g i) = 0}.Finite := by
  classical
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · exact Set.Subsingleton.finite fun x _ y _ => funext fun i => absurd (hg i) (Nat.not_lt_zero _)
  set f : Fin e → MvPolynomial (Fin e) F := fun i => X i ^ q + g i with hf
  have hXq : ∀ i, (X i ^ q : MvPolynomial (Fin e) F) = monomial (Finsupp.single i q) 1 :=
    fun i => X_pow_eq_monomial
  have hlt : ∀ i, degLex.degree (g i) ≺[degLex] Finsupp.single i q := by
    intro i
    have h0 : (0 : Fin e →₀ ℕ) ≺[degLex] Finsupp.single i q := by
      rw [degLex_lt_iff, Finsupp.DegLex.lt_iff]
      left
      simpa using hq
    refine (degree_lt_iff h0).2 fun c hc => ?_
    rw [degLex_lt_iff, Finsupp.DegLex.lt_iff]
    left
    show Finsupp.degree c < Finsupp.degree (Finsupp.single i q)
    rw [Finsupp.degree_single]
    exact (le_totalDegree hc).trans_lt (hg i)
  have hdegX : ∀ i, degLex.degree (X i ^ q : MvPolynomial (Fin e) F) = Finsupp.single i q := by
    intro i
    rw [hXq, degree_monomial]
    simp
  have hdeg : ∀ i, degLex.degree (f i) = Finsupp.single i q := fun i => by
    rw [hf, degree_add_of_lt (by rw [hdegX]; exact hlt i), hdegX]
  have hlc : ∀ i, degLex.leadingCoeff (f i) = 1 := fun i => by
    rw [hf, leadingCoeff_add_of_lt (by rw [hdegX]; exact hlt i), hXq, leadingCoeff_monomial]
  set I : Ideal (MvPolynomial (Fin e) F) := Ideal.span (Set.range f)
  set T : Set (Fin e →₀ ℕ) := {c | ∀ i, c i < q}
  have hT : T.Finite := (Finsupp.finite_of_degree_le (e * q)).subset fun c hc => by
    show c.degree ≤ e * q
    rw [Finsupp.degree_eq_sum]
    simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => (hc i).le
  have : Finite T := hT.to_subtype
  have hsurj : Function.Surjective
      ((Ideal.Quotient.mkₐ F I).toLinearMap ∘ₗ (restrictSupport F T).subtype) := by
    intro v
    obtain ⟨f₀, rfl⟩ := Ideal.Quotient.mk_surjective v
    obtain ⟨l, r, hfr, -, hr⟩ := degLex.div_set (B := Set.range f)
      (by rintro _ ⟨i, rfl⟩; rw [hlc]; exact isUnit_one) f₀
    refine ⟨⟨r, (mem_restrictSupport_iff _).2 fun c hc i => ?_⟩, ?_⟩
    · have := hr c hc (f i) ⟨i, rfl⟩
      rw [hdeg, Finsupp.single_le_iff] at this
      exact not_le.1 this
    · simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
        AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk]
      refine (Ideal.Quotient.eq.2 ?_).symm
      rw [hfr, add_sub_cancel_right]
      have hl := LinearMap.mem_range_self
        (Finsupp.linearCombination (MvPolynomial (Fin e) F)
          (fun b : Set.range f => (b : MvPolynomial (Fin e) F))) l
      rwa [Finsupp.range_linearCombination, Subtype.range_coe] at hl
  have : Module.Finite F (restrictSupport F T) := Module.Finite.of_basis (basisRestrictSupport F T)
  have : Module.Finite F (MvPolynomial (Fin e) F ⧸ I) := Module.Finite.of_surjective _ hsurj
  have hI : ∀ x : Fin e → F, (∀ i, eval x (f i) = 0) → ∀ a ∈ I, aeval x a = 0 := by
    intro x hx a ha
    refine (Ideal.span_le (I := RingHom.ker (aeval x : MvPolynomial (Fin e) F →ₐ[F] F))).2 ?_ ha
    rintro _ ⟨i, rfl⟩
    simpa [RingHom.mem_ker, coe_aeval_eq_eval] using hx i
  have hfin : Finite (MvPolynomial (Fin e) F ⧸ I →ₐ[F] F) :=
    (linearIndependent_toLinearMap F (MvPolynomial (Fin e) F ⧸ I) F).finite
  refine Set.finite_coe_iff.1 (Finite.of_injective
    (fun x : {x : Fin e → F | ∀ i, eval x (X i ^ q + g i) = 0} =>
      Ideal.Quotient.liftₐ I (aeval x.1) (hI x.1 x.2)) fun x y hxy => Subtype.ext (funext fun i => ?_))
  simpa [Ideal.Quotient.liftₐ_apply] using
    DFunLike.congr_fun hxy (Ideal.Quotient.mk I (X i))

/-- For `1 < p` and a coefficient family `c` whose second block is the identity in the top
`p`-degree `D`, the zero set of the twist system of `c` over a fixed first block `s₀` is finite:
it is the zero set of `X_i ^ (p ^ D) + g_i` with `deg g_i < p ^ D`. -/
theorem finite_twistFiber {κ : Type*} [Field κ] {p : ℕ} (hp : 1 < p) {e D : ℕ}
    {c : Fin e → Fin e ⊕ Fin e → Fin (D + 1) → HahnSeries ℝ κ}
    (htop : ∀ i j, c i (Sum.inr j) (Fin.last D) = if i = j then 1 else 0)
    (s₀ : Fin e → HahnSeries ℝ κ) :
    {s' : Fin e → HahnSeries ℝ κ | ∀ i, eval (Sum.elim s₀ s') (twistPoly p c i) = 0}.Finite := by
  classical
  set g : Fin e → MvPolynomial (Fin e) (HahnSeries ℝ κ) := fun i =>
    (∑ j, ∑ d : Fin D, C (c i (Sum.inr j) d.castSucc) * X j ^ p ^ (d : ℕ)) +
      C (∑ j, ∑ d, c i (Sum.inl j) d * s₀ j ^ p ^ (d : ℕ)) with hg
  have hpos : 0 < p ^ D := pow_pos (by omega) D
  have hdeg : ∀ i, (g i).totalDegree < p ^ D := by
    intro i
    refine (totalDegree_add _ _).trans_lt (max_lt ?_ (by rw [totalDegree_C]; exact hpos))
    refine (totalDegree_finsetSum _ _).trans_lt
      ((Finset.sup_lt_iff (by rw [Nat.bot_eq_zero]; exact hpos)).2 fun j _ => ?_)
    refine (totalDegree_finsetSum _ _).trans_lt
      ((Finset.sup_lt_iff (by rw [Nat.bot_eq_zero]; exact hpos)).2 fun d _ => ?_)
    refine (totalDegree_mul _ _).trans_lt ?_
    simpa using Nat.pow_lt_pow_right hp d.isLt
  have key : ∀ (s' : Fin e → HahnSeries ℝ κ) i,
      eval (Sum.elim s₀ s') (twistPoly p c i) = eval s' (X i ^ p ^ D + g i) := by
    intro s' i
    simp only [twistPoly, hg, map_sum, map_add, map_mul, map_pow, eval_C, eval_X,
      Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    simp only [Fin.sum_univ_castSucc (n := D), htop, ite_mul, one_mul, zero_mul,
      Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Fin.val_last,
      Fin.val_castSucc]
    ring
  exact (finite_zeroSet_of_monic g hdeg).subset fun s' hs' i => by rw [← key]; exact hs' i

end Singularity.Charts.Letter
