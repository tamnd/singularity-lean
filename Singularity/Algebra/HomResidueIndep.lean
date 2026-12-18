/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

/-!
# Residue independence of quotients of power series

This file is part of item PC.9, step 3, of the route for Statement P on issue #1432. It is the algebraic core of the residue condition in the codimension of a link frame at a point. Let `R` be a local ring and let `F_i`, `G_i`, `i < ρ`, be power series over `R`. The family of quotients `F_i / G_i` is residue independent (`Singularity.MvPowerSeries.HomResidueIndep`) if for every `D` and every polynomial `q` over `R` with a unit coefficient and degree at most `D` in each variable, the form `∑_α q_α ∏_i F_i^(α_i) G_i^(D - α_i)` (`Singularity.MvPowerSeries.residueForm`) has a unit coefficient. Over the residue field this says that the reductions of the quotients are algebraically independent.

The main result is the fresh variable lemma (`Singularity.MvPowerSeries.HomResidueIndep.cons`). Let `V` be a set of variables such that every coefficient of the `F_i` and `G_i` at a monomial that involves `V` lies in the maximal ideal, and let `h` have a unit coefficient at a monomial that involves `V`. Then `h / 1` can be added to the family.

## The proof

1. A coefficient of a series over the local ring `R` is a unit exactly when its residue is not zero, so a series has a unit coefficient exactly when its image over the residue field `κ` is not zero (`Singularity.MvPowerSeries.exists_isUnit_coeff_iff`).
2. Over `κ`, the series whose coefficients vanish at every monomial that involves `V` form a subring `S₀`. A series `h` with a nonzero coefficient at such a monomial is not a root of any nonzero polynomial over `S₀`. Write `h = h₀ + g` with `h₀ ∈ S₀` and every monomial of `g` involving `V`, so `g ≠ 0`. If `P(h) = 0` then `g` divides `P(h₀)`, so `P(h₀)` lies in `S₀` and has no monomial free of `V`, hence `P(h₀) = 0`. Then `P = (X - h₀) P₂`, and `g P₂(h) = 0` gives `P₂(h) = 0` with `P₂` of smaller degree, since `κ⟦σ⟧` is a domain.
3. Group the form of `q` for the longer family by the exponent `j` of the new variable: it is `∑_j h^j Φ_j`, where `Φ_j` is the form of the slice `q_j` of `q` for the old family. Over `κ` every `Φ_j` lies in `S₀`, and the slice that contains the unit coefficient of `q` gives `Φ_j ≠ 0` by the independence of the old family. So step 2 applies.

No assumption on the characteristic is used.

## Main definitions

* `Singularity.MvPowerSeries.residueForm`: the form `∑_α q_α ∏_i F_i^(α_i) G_i^(D - α_i)`.
* `Singularity.MvPowerSeries.HomResidueIndep`: residue independence of the quotients `F_i / G_i`.

## Main results

* `Singularity.MvPowerSeries.HomResidueIndep.zero`: the empty family is residue independent.
* `Singularity.MvPowerSeries.HomResidueIndep.cons`: the fresh variable lemma.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open IsLocalRing

namespace Singularity

namespace MvPowerSeries

variable {σ R : Type*}

section Form

variable [CommRing R] {ρ : ℕ}

/-- The form `∑_α q_α ∏_i F_i^(α_i) G_i^(D - α_i)` of a polynomial `q` in `ρ` variables for the families `F` and `G` of power series. -/
noncomputable def residueForm (F G : Fin ρ → _root_.MvPowerSeries σ R) (D : ℕ)
    (q : MvPolynomial (Fin ρ) R) : _root_.MvPowerSeries σ R :=
  ∑ α ∈ q.support, _root_.MvPowerSeries.C (q.coeff α) * ∏ i, F i ^ α i * G i ^ (D - α i)

/-- **Residue independence.** The quotients `F_i / G_i` are residue independent: for every `D` and every polynomial `q` with a unit coefficient and degree at most `D` in each variable, the form `∑_α q_α ∏_i F_i^(α_i) G_i^(D - α_i)` has a unit coefficient. Over a local ring this says that the reductions of the quotients to the residue field are algebraically independent. -/
def HomResidueIndep (F G : Fin ρ → _root_.MvPowerSeries σ R) : Prop :=
  ∀ (D : ℕ) (q : MvPolynomial (Fin ρ) R), (∃ α, IsUnit (q.coeff α)) → (∀ i, q.degreeOf i ≤ D) →
    ∃ d, IsUnit (_root_.MvPowerSeries.coeff d (residueForm F G D q))

end Form

section Residue

variable [CommRing R] [IsLocalRing R]

/-- A power series over a local ring has a unit coefficient exactly when its image over the residue field is not zero. -/
theorem exists_isUnit_coeff_iff (Φ : _root_.MvPowerSeries σ R) :
    (∃ d, IsUnit (_root_.MvPowerSeries.coeff d Φ)) ↔
      _root_.MvPowerSeries.map (residue R) Φ ≠ 0 := by
  constructor
  · rintro ⟨d, hd⟩ h
    have := congrArg (_root_.MvPowerSeries.coeff d) h
    rw [_root_.MvPowerSeries.coeff_map, map_zero] at this
    exact (residue_ne_zero_iff_isUnit _).2 hd this
  · intro h
    by_contra hc
    push Not at hc
    apply h
    ext d
    rw [_root_.MvPowerSeries.coeff_map, map_zero]
    by_contra h'
    exact hc d ((residue_ne_zero_iff_isUnit _).1 h')

omit [IsLocalRing R] in
/-- The empty family is residue independent: the form of a polynomial in no variables is its constant coefficient. -/
theorem HomResidueIndep.zero (F G : Fin 0 → _root_.MvPowerSeries σ R) : HomResidueIndep F G := by
  classical
  intro D q hq _
  obtain ⟨α, hα⟩ := hq
  have hα0 : α = 0 := Subsingleton.elim _ _
  subst hα0
  refine ⟨0, ?_⟩
  have hs : q.support ⊆ {0} := fun β _ => Finset.mem_singleton.2 (Subsingleton.elim _ _)
  simp only [residueForm, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  rw [Finset.sum_subset hs (fun β _ hβ => by rw [MvPolynomial.notMem_support_iff.1 hβ, map_zero]),
    Finset.sum_singleton, _root_.MvPowerSeries.coeff_zero_C]
  exact hα

end Residue

section Fresh

variable {K : Type*} [Field K]

/-- The subring of the series over `K` with no monomial that involves a variable of `V`. -/
private def avoidSubring (V : σ → Prop) : Subring (_root_.MvPowerSeries σ K) where
  carrier := {f | ∀ d : σ →₀ ℕ, (∃ s, V s ∧ d s ≠ 0) → _root_.MvPowerSeries.coeff d f = 0}
  mul_mem' := by
    classical
    intro f g hf hg d hd
    rw [_root_.MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    obtain ⟨s, hs, hds⟩ := hd
    rw [Finset.mem_antidiagonal] at hp
    by_cases h1 : p.1 s = 0
    · have h2 : p.2 s ≠ 0 := by
        intro h2
        apply hds
        rw [← hp, Finsupp.add_apply, h1, h2]
      rw [hg p.2 ⟨s, hs, h2⟩, mul_zero]
    · rw [hf p.1 ⟨s, hs, h1⟩, zero_mul]
  one_mem' := by
    classical
    rintro d ⟨s, hs, hds⟩
    rw [_root_.MvPowerSeries.coeff_one, ite_eq_right]
    rintro rfl
    exact hds rfl
  add_mem' := by
    intro f g hf hg d hd
    rw [map_add, hf d hd, hg d hd, add_zero]
  zero_mem' := fun d _ => map_zero _
  neg_mem' := by
    intro f hf d hd
    rw [map_neg, hf d hd, neg_zero]

private theorem mem_avoidSubring {V : σ → Prop} {f : _root_.MvPowerSeries σ K} :
    f ∈ avoidSubring V ↔
      ∀ d : σ →₀ ℕ, (∃ s, V s ∧ d s ≠ 0) → _root_.MvPowerSeries.coeff d f = 0 :=
  Iff.rfl

private theorem C_mem_avoidSubring (V : σ → Prop) (a : K) :
    _root_.MvPowerSeries.C a ∈ avoidSubring V := by
  classical
  refine mem_avoidSubring.2 ?_
  rintro d ⟨s, hs, hds⟩
  rw [_root_.MvPowerSeries.coeff_C, ite_eq_right]
  rintro rfl
  exact hds rfl

/-- A multiple of a series all of whose monomials involve `V` has the same property. -/
private theorem coeff_eq_zero_of_dvd {V : σ → Prop} {g x : _root_.MvPowerSeries σ K}
    (hg : ∀ d : σ →₀ ℕ, (∀ s, V s → d s = 0) → _root_.MvPowerSeries.coeff d g = 0) (hx : g ∣ x)
    (d : σ →₀ ℕ) (hd : ∀ s, V s → d s = 0) : _root_.MvPowerSeries.coeff d x = 0 := by
  classical
  obtain ⟨y, rfl⟩ := hx
  rw [_root_.MvPowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Finset.mem_antidiagonal] at hp
  rw [hg p.1 fun s hs => ?_, zero_mul]
  have := hd s hs
  rw [← hp, Finsupp.add_apply] at this
  omega

/-- A series with a nonzero coefficient at a monomial that involves `V` is not a root of a nonzero polynomial over the subring of series with no monomial that involves `V`. -/
private theorem eval₂_avoid_ne_zero (V : σ → Prop) (h : _root_.MvPowerSeries σ K)
    (hh : ∃ d : σ →₀ ℕ, (∃ s, V s ∧ d s ≠ 0) ∧ _root_.MvPowerSeries.coeff d h ≠ 0) :
    ∀ (n : ℕ) (P : Polynomial (avoidSubring V)), P.natDegree = n → P ≠ 0 →
      P.eval₂ (avoidSubring V).subtype h ≠ 0 := by
  classical
  let h₀ : _root_.MvPowerSeries σ K := fun d =>
    if ∃ s, V s ∧ d s ≠ 0 then 0 else _root_.MvPowerSeries.coeff d h
  have hh₀ : h₀ ∈ avoidSubring V := mem_avoidSubring.2 fun d hd => by
    rw [_root_.MvPowerSeries.coeff_apply]
    exact ite_eq_left hd
  let g := h - h₀
  have hg : ∀ d : σ →₀ ℕ, (∀ s, V s → d s = 0) → _root_.MvPowerSeries.coeff d g = 0 := by
    intro d hd
    have hn : ¬ ∃ s, V s ∧ d s ≠ 0 := fun ⟨s, hs, h'⟩ => h' (hd s hs)
    rw [map_sub, _root_.MvPowerSeries.coeff_apply h₀, sub_eq_zero]
    exact (ite_eq_right hn).symm
  have hg0 : g ≠ 0 := by
    obtain ⟨d, hd, hne⟩ := hh
    intro hg0
    apply hne
    have := congrArg (_root_.MvPowerSeries.coeff d) hg0
    rw [map_sub, _root_.MvPowerSeries.coeff_apply h₀, map_zero, sub_eq_zero] at this
    rw [this]
    exact ite_eq_left hd
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro P hn hP hev
  let a : avoidSubring V := ⟨h₀, hh₀⟩
  have hroot : P.IsRoot a := by
    have hdvd : g ∣ (P.map (avoidSubring V).subtype).eval h -
        (P.map (avoidSubring V).subtype).eval h₀ := Polynomial.sub_dvd_eval_sub _ _ _
    rw [Polynomial.eval_map, hev, zero_sub, dvd_neg, Polynomial.eval_map,
      show h₀ = (avoidSubring V).subtype a from rfl, Polynomial.eval₂_at_apply] at hdvd
    have hmem := mem_avoidSubring.1 (P.eval a).2
    show P.eval a = 0
    refine Subtype.ext ?_
    rw [ZeroMemClass.coe_zero]
    ext d
    rw [map_zero]
    by_cases hd : ∃ s, V s ∧ d s ≠ 0
    · exact hmem d hd
    · push Not at hd
      exact coeff_eq_zero_of_dvd hg hdvd d hd
  have hmul := Polynomial.mul_divByMonic_eq_iff_isRoot.2 hroot
  set P₂ := P /ₘ (Polynomial.X - Polynomial.C a)
  have hP₂ : P₂ ≠ 0 := by
    intro h₂
    apply hP
    rw [← hmul, h₂, mul_zero]
  have hdeg : P₂.natDegree < n := by
    rw [← hn, ← hmul, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero a) hP₂,
      Polynomial.natDegree_X_sub_C]
    omega
  apply ih _ hdeg P₂ rfl hP₂
  have hfac : P.eval₂ (avoidSubring V).subtype h = g * P₂.eval₂ (avoidSubring V).subtype h := by
    conv_lhs => rw [← hmul]
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
    rfl
  rw [hfac] at hev
  exact (mul_eq_zero.1 hev).resolve_left hg0

/-- A combination `∑_j c_j h^j` with coefficients free of `V`, not all zero, does not vanish when `h` has a nonzero coefficient at a monomial that involves `V`. -/
private theorem sum_mul_pow_ne_zero (V : σ → Prop) (h : _root_.MvPowerSeries σ K)
    (hh : ∃ d : σ →₀ ℕ, (∃ s, V s ∧ d s ≠ 0) ∧ _root_.MvPowerSeries.coeff d h ≠ 0)
    (J : Finset ℕ) (c : ℕ → _root_.MvPowerSeries σ K) (hc : ∀ j, c j ∈ avoidSubring V)
    (hne : ∃ j ∈ J, c j ≠ 0) : ∑ j ∈ J, c j * h ^ j ≠ 0 := by
  classical
  let P : Polynomial (avoidSubring V) :=
    ∑ j ∈ J, Polynomial.monomial j (⟨c j, hc j⟩ : avoidSubring V)
  have hP : P ≠ 0 := by
    obtain ⟨j₀, hj₀, hc₀⟩ := hne
    intro hP0
    apply hc₀
    have := congrArg (fun p : Polynomial (avoidSubring V) =>
      ((p.coeff j₀ : avoidSubring V) : _root_.MvPowerSeries σ K)) hP0
    simpa [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, hj₀] using this
  have := eval₂_avoid_ne_zero V h hh _ P rfl hP
  simpa [P, Polynomial.eval₂_finsetSum, Polynomial.eval₂_monomial] using this

end Fresh

section Cons

variable [CommRing R] [IsLocalRing R] {ρ : ℕ}

omit [IsLocalRing R] in
/-- The form of `q` for the families `cons h F` and `cons 1 G` is `∑_j h^j Φ_j`, where `Φ_j` is the form for `F` and `G` of the slice of `q` at exponent `j` of the first variable. -/
private theorem residueForm_cons (F G : Fin ρ → _root_.MvPowerSeries σ R)
    (h : _root_.MvPowerSeries σ R) (D : ℕ) (q : MvPolynomial (Fin (ρ + 1)) R) :
    residueForm (Fin.cons h F : Fin (ρ + 1) → _root_.MvPowerSeries σ R)
        (Fin.cons 1 G : Fin (ρ + 1) → _root_.MvPowerSeries σ R) D q =
      ∑ j ∈ q.support.image (fun α => α 0),
        residueForm F G D ((MvPolynomial.finSuccEquiv R ρ q).coeff j) * h ^ j := by
  classical
  unfold residueForm
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun α : Fin (ρ + 1) →₀ ℕ => α 0)
    (t := q.support.image fun α => α 0) (fun α hα => Finset.mem_image_of_mem _ hα)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_nbij' (fun α => Finsupp.tail α) (fun β => Finsupp.cons j β) ?_ ?_ ?_ ?_ ?_
  · intro α hα
    rw [Finset.mem_filter] at hα
    rw [MvPolynomial.mem_support_iff, MvPolynomial.finSuccEquiv_coeff_coeff, ← hα.2,
      Finsupp.cons_tail]
    exact MvPolynomial.mem_support_iff.1 hα.1
  · intro β hβ
    rw [MvPolynomial.mem_support_iff, MvPolynomial.finSuccEquiv_coeff_coeff] at hβ
    rw [Finset.mem_filter, Finsupp.cons_zero]
    exact ⟨MvPolynomial.mem_support_iff.2 hβ, rfl⟩
  · intro α hα
    rw [Finset.mem_filter] at hα
    rw [← hα.2, Finsupp.cons_tail]
  · intro β _
    exact Finsupp.tail_cons _ _
  · intro α hα
    rw [Finset.mem_filter] at hα
    rw [MvPolynomial.finSuccEquiv_coeff_coeff, ← hα.2, Finsupp.cons_tail, Fin.prod_univ_succ,
      Fin.cons_zero, Fin.cons_zero, one_pow, mul_one]
    simp only [Fin.cons_succ, Finsupp.tail_apply]
    ring

/-- The image over the residue field of a form for families with no residue at monomials that involve `V` has no monomial that involves `V`. -/
private theorem map_residueForm_mem {V : σ → Prop} (F G : Fin ρ → _root_.MvPowerSeries σ R)
    (hFV : ∀ i d, (∃ s, V s ∧ d s ≠ 0) →
      _root_.MvPowerSeries.coeff d (F i) ∈ maximalIdeal R ∧
        _root_.MvPowerSeries.coeff d (G i) ∈ maximalIdeal R)
    (D : ℕ) (q : MvPolynomial (Fin ρ) R) :
    _root_.MvPowerSeries.map (residue R) (residueForm F G D q) ∈ avoidSubring V := by
  have hF : ∀ i, _root_.MvPowerSeries.map (residue R) (F i) ∈ avoidSubring V :=
    fun i => mem_avoidSubring.2 fun d hd => by
    rw [_root_.MvPowerSeries.coeff_map, residue_eq_zero_iff]
    exact (hFV i d hd).1
  have hG : ∀ i, _root_.MvPowerSeries.map (residue R) (G i) ∈ avoidSubring V :=
    fun i => mem_avoidSubring.2 fun d hd => by
    rw [_root_.MvPowerSeries.coeff_map, residue_eq_zero_iff]
    exact (hFV i d hd).2
  unfold residueForm
  rw [map_sum]
  refine Subring.sum_mem _ fun α _ => ?_
  rw [map_mul, _root_.MvPowerSeries.map_C, map_prod]
  refine Subring.mul_mem _ (C_mem_avoidSubring V _) (Subring.prod_mem _ fun i _ => ?_)
  rw [map_mul, map_pow, map_pow]
  exact Subring.mul_mem _ (Subring.pow_mem _ (hF i) _) (Subring.pow_mem _ (hG i) _)

/-- **Fresh variables.** Let the quotients `F_i / G_i` be residue independent, with every coefficient of `F_i` and `G_i` at a monomial that involves a variable of `V` in the maximal ideal. If `h` has a unit coefficient at a monomial that involves `V`, then the quotients `h / 1, F_0 / G_0, ..., F_(ρ-1) / G_(ρ-1)` are residue independent. -/
theorem HomResidueIndep.cons {V : σ → Prop} {F G : Fin ρ → _root_.MvPowerSeries σ R}
    (hind : HomResidueIndep F G)
    (hFV : ∀ i d, (∃ s, V s ∧ d s ≠ 0) →
      _root_.MvPowerSeries.coeff d (F i) ∈ maximalIdeal R ∧
        _root_.MvPowerSeries.coeff d (G i) ∈ maximalIdeal R)
    {h : _root_.MvPowerSeries σ R}
    (hh : ∃ d : σ →₀ ℕ, (∃ s, V s ∧ d s ≠ 0) ∧ IsUnit (_root_.MvPowerSeries.coeff d h)) :
    HomResidueIndep (Fin.cons h F : Fin (ρ + 1) → _root_.MvPowerSeries σ R)
      (Fin.cons 1 G : Fin (ρ + 1) → _root_.MvPowerSeries σ R) := by
  classical
  intro D q hq hdeg
  rw [exists_isUnit_coeff_iff, residueForm_cons, map_sum]
  simp only [map_mul, map_pow]
  refine sum_mul_pow_ne_zero V _ ?_ _ _ (fun j => map_residueForm_mem F G hFV D _) ?_
  · obtain ⟨d, hd, hu⟩ := hh
    refine ⟨d, hd, ?_⟩
    rw [_root_.MvPowerSeries.coeff_map]
    exact (residue_ne_zero_iff_isUnit _).2 hu
  · obtain ⟨α, hα⟩ := hq
    refine ⟨α 0, Finset.mem_image_of_mem _ (MvPolynomial.mem_support_iff.2 hα.ne_zero), ?_⟩
    rw [← exists_isUnit_coeff_iff]
    refine hind D _ ⟨Finsupp.tail α, ?_⟩ fun i => ?_
    · rw [MvPolynomial.finSuccEquiv_coeff_coeff, Finsupp.cons_tail]
      exact hα
    · exact (MvPolynomial.degreeOf_coeff_finSuccEquiv q i _).trans (hdeg i.succ)

end Cons

end MvPowerSeries

end Singularity
