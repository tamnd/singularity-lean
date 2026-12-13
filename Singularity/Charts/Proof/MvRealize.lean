/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.CoordinateBall

/-!
# Realization of a map into multivariable power series

The device A tuple of Statement P (item PC.9 of #1432; item T1 of the device A tuple) moves a
point along a tuple `X = (X_i)_{i ∈ σ}` and not along one Gauss element. The flow is a
`k`-algebra map `ψ : L → L⟦X_i : i ∈ σ⟧`, and its realization at `X` is
`Q_X(f) = Σ_e coeff_e ψ(f) X^e`, a sum over the multi-indices `e : σ →₀ ℕ`. Iterating the
realization of one variable (`Charts.FormalFlow.realize`) does not give it, since `ψ` lives only on
`L`.

Ω carries no topology, so `Q_X(f)` is the sum of a small family of Hahn series
(`Charts.IsSmall`), and `0` when the family is not small. Where the families are small, `Q_X` is
additive and multiplicative: the product of two sums is the sum of the product family, regrouped
along the antidiagonals of the multi-indices (`Charts.hsum_eq_of_hasAntidiagonal`). If `|X_i| ≤ m`
with `m < 1` and the coefficients of `ψ` on a subalgebra `R` have size at most `1`, the terms are
at most `m^|e|`, so the families are small (`Charts.isSmall_of_le_mul_pow`) and `Q_X` is a
`k`-algebra map on `R` that moves each element by at most `m`.

## Main definitions and results

* `Charts.hsum_eq_of_hasAntidiagonal`: the Cauchy product of summable families over a monoid with
  antidiagonals.
* `Charts.mvRealizeTerm`, `Charts.mvRealize`: the terms `coeff_e ψ(f) X^e` and the realization.
* `Charts.mvRealize_add_of`, `Charts.mvRealize_mul_of`: additivity and multiplicativity where the
  families are small.
* `Charts.absVal_mvRealizeTerm_le`, `Charts.isSmall_mvRealizeTerm`: the terms are at most
  `C m^|e|`, so they form a small family.
* `Charts.mvSubalgebraRealize`: the realization as a `k`-algebra map on a subalgebra `R` on which
  the coefficients have size at most `1`.
* `Charts.absVal_mvRealize_sub_le`, `Charts.absVal_mvRealize_le`: on `R` it moves each element by
  at most `m`, and it does not increase absolute values where `|coeff_e ψ(f)| m^|e| ≤ |f|`.
-/

open NNReal

universe u

namespace Singularity.Charts

section Summable

variable {κ : Type*} [Field κ]

/-- **The Cauchy product of summable families** over a monoid with antidiagonals: a family `t` on
`A` whose terms are the sums of a family `s` on `A × A` along the antidiagonals has the same sum as
`s`. -/
theorem hsum_eq_of_hasAntidiagonal {A : Type*} [AddCommMonoid A] [Finset.HasAntidiagonal A]
    (s : HahnSeries.SummableFamily ℝ κ (A × A)) (t : HahnSeries.SummableFamily ℝ κ A)
    (h : ∀ e, t e = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal e, s p) : t.hsum = s.hsum := by
  classical
  ext γ
  set S := (s.finite_co_support' γ).toFinset
  set T := S.image fun p => p.1 + p.2
  have hdisj : (T : Set A).PairwiseDisjoint Finset.HasAntidiagonal.antidiagonal := by
    intro e _ e' _ hee'
    refine Finset.disjoint_left.2 fun p hp hp' => hee' ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp hp'
    rw [← hp, hp']
  have hs : {p | (s p).coeff γ ≠ 0} ⊆ ↑(T.biUnion Finset.HasAntidiagonal.antidiagonal) := by
    intro p hp
    simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe]
    exact ⟨p.1 + p.2, Finset.mem_image.2 ⟨p, (Set.Finite.mem_toFinset _).2 hp, rfl⟩,
      Finset.HasAntidiagonal.mem_antidiagonal.2 rfl⟩
  have ht : {e | (t e).coeff γ ≠ 0} ⊆ ↑T := by
    intro e he
    simp only [Set.mem_ofPred_eq, h e, HahnSeries.coeff_sum] at he
    obtain ⟨p, hp, hp0⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
    exact Finset.mem_image.2 ⟨p, (Set.Finite.mem_toFinset _).2 hp0,
      Finset.HasAntidiagonal.mem_antidiagonal.1 hp⟩
  rw [HahnSeries.SummableFamily.coeff_hsum_eq_sum_of_subset ht,
    HahnSeries.SummableFamily.coeff_hsum_eq_sum_of_subset hs, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [h e, HahnSeries.coeff_sum]

/-- The sum of two small families is small. -/
theorem IsSmall.add {α : Type*} {x y : α → HahnSeries ℝ κ} (hx : IsSmall x) (hy : IsSmall y) :
    IsSmall (x + y) := by
  intro ε hε
  refine ((hx ε hε).union (hy ε hε)).subset fun i (hi : ε ≤ absVal (x i + y i)) => ?_
  by_contra hni
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hni
  exact (hi.trans (absVal.map_add _ _)).not_gt (max_lt hni.1 hni.2)

end Summable

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {L : IntermediateField k (HahnSeries ℝ κ)} {σ : Type*}

/-- The terms `coeff_e ψ(f) X^e` of the realization of `ψ : L → L⟦X⟧` at the tuple `X`. -/
noncomputable def mvRealizeTerm (ψ : L →ₐ[k] MvPowerSeries σ L) (X : σ → HahnSeries ℝ κ) (f : L)
    (e : σ →₀ ℕ) : HahnSeries ℝ κ :=
  ((MvPowerSeries.coeff e (ψ f) : L) : HahnSeries ℝ κ) * e.prod fun i n => X i ^ n

open Classical in
/-- The realization `Q_X(f) = Σ_e coeff_e ψ(f) X^e` of `ψ : L → L⟦X⟧` at the tuple `X`: the sum
of the small family of its terms, and `0` when the family is not small. -/
noncomputable def mvRealize (ψ : L →ₐ[k] MvPowerSeries σ L) (X : σ → HahnSeries ℝ κ) (f : L) :
    HahnSeries ℝ κ :=
  if h : IsSmall (mvRealizeTerm ψ X f) then h.family.hsum else 0

variable {ψ : L →ₐ[k] MvPowerSeries σ L} {X : σ → HahnSeries ℝ κ}

theorem mvRealize_eq {f : L} (h : IsSmall (mvRealizeTerm ψ X f)) :
    mvRealize ψ X f = h.family.hsum :=
  dite_eq_left h

/-- The term of degree `0` is the constant coefficient. -/
theorem mvRealizeTerm_zero (f : L) :
    mvRealizeTerm ψ X f 0 = ((MvPowerSeries.constantCoeff (ψ f) : L) : HahnSeries ℝ κ) := by
  rw [mvRealizeTerm, Finsupp.prod_zero_index, mul_one]
  rfl

theorem mvRealizeTerm_add (f g : L) (e : σ →₀ ℕ) :
    mvRealizeTerm ψ X (f + g) e = mvRealizeTerm ψ X f e + mvRealizeTerm ψ X g e := by
  simp only [mvRealizeTerm, map_add, IntermediateField.coe_add, add_mul]

/-- The terms of the realization of a product are the sums of products of terms along the
antidiagonals. -/
theorem mvRealizeTerm_mul [DecidableEq σ] (f g : L) (e : σ →₀ ℕ) :
    mvRealizeTerm ψ X (f * g) e = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal e,
      mvRealizeTerm ψ X f p.1 * mvRealizeTerm ψ X g p.2 := by
  rw [mvRealizeTerm, map_mul, MvPowerSeries.coeff_mul, AddSubmonoidClass.coe_finsetSum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hp, mvRealizeTerm, mvRealizeTerm,
    IntermediateField.coe_mul,
    Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  ring

open Classical in
theorem mvRealizeTerm_algebraMap (c : k) (e : σ →₀ ℕ) :
    mvRealizeTerm ψ X (algebraMap k L c) e =
      if e = 0 then ((algebraMap k L c : L) : HahnSeries ℝ κ) else 0 := by
  classical
  rw [mvRealizeTerm, AlgHom.commutes, MvPowerSeries.algebraMap_apply, MvPowerSeries.coeff_C]
  split_ifs with he
  · rw [he, Finsupp.prod_zero_index, mul_one]
  · rw [IntermediateField.coe_zero, zero_mul]

theorem isSmall_mvRealizeTerm_algebraMap (c : k) :
    IsSmall (mvRealizeTerm ψ X (algebraMap k L c)) := by
  intro ε hε
  refine (Set.finite_singleton (0 : σ →₀ ℕ)).subset fun e he => ?_
  by_contra h0
  have he' : ε ≤ absVal (mvRealizeTerm ψ X (algebraMap k L c) e) := he
  rw [mvRealizeTerm_algebraMap, ite_eq_right fun h => h0 (Set.mem_singleton_iff.2 h), map_zero] at he'
  exact hε.not_ge he'

theorem mvRealize_algebraMap (c : k) :
    mvRealize ψ X (algebraMap k L c) = algebraMap k (HahnSeries ℝ κ) c := by
  rw [mvRealize_eq (isSmall_mvRealizeTerm_algebraMap c),
    IsSmall.hsum_eq_sum (isSmall_mvRealizeTerm_algebraMap c) (s := {0}) fun e he => by
      rw [mvRealizeTerm_algebraMap, ite_eq_right (Finset.notMem_singleton.1 he)],
    Finset.sum_singleton, mvRealizeTerm_algebraMap, ite_eq_left rfl]
  rfl

theorem mvRealize_zero : mvRealize ψ X 0 = 0 := by
  simpa using mvRealize_algebraMap (ψ := ψ) (X := X) 0

theorem mvRealize_one : mvRealize ψ X 1 = 1 := by
  simpa using mvRealize_algebraMap (ψ := ψ) (X := X) 1

/-- Realization is additive where the families are small. -/
theorem mvRealize_add_of {f g : L} (hf : IsSmall (mvRealizeTerm ψ X f))
    (hg : IsSmall (mvRealizeTerm ψ X g)) (hfg : IsSmall (mvRealizeTerm ψ X (f + g))) :
    mvRealize ψ X (f + g) = mvRealize ψ X f + mvRealize ψ X g := by
  rw [mvRealize_eq hf, mvRealize_eq hg, mvRealize_eq hfg, ← HahnSeries.SummableFamily.hsum_add]
  congr 1
  ext e : 1
  simp only [IsSmall.family_apply, HahnSeries.SummableFamily.add_apply, mvRealizeTerm_add]

/-- Realization is multiplicative where the families are small: the Cauchy product. -/
theorem mvRealize_mul_of {f g : L} (hf : IsSmall (mvRealizeTerm ψ X f))
    (hg : IsSmall (mvRealizeTerm ψ X g)) (hfg : IsSmall (mvRealizeTerm ψ X (f * g))) :
    mvRealize ψ X (f * g) = mvRealize ψ X f * mvRealize ψ X g := by
  classical
  rw [mvRealize_eq hf, mvRealize_eq hg, mvRealize_eq hfg, ← HahnSeries.SummableFamily.hsum_mul]
  refine hsum_eq_of_hasAntidiagonal _ _ fun e => ?_
  rw [IsSmall.family_apply, mvRealizeTerm_mul]
  rfl

/-- A monomial in a tuple of size at most `m` has size at most `m^|e|`. -/
theorem absVal_prod_pow_le {m : ℝ≥0} (hX : ∀ i, absVal (X i) ≤ m) (e : σ →₀ ℕ) :
    absVal (e.prod fun i n => X i ^ n) ≤ m ^ e.degree := by
  rw [map_finsuppProd, Finsupp.prod, Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod fun i _ => ?_
  rw [map_pow]
  exact pow_le_pow_left₀ zero_le (hX i) _

/-- With coefficients of size at most `C` and `|X_i| ≤ m`, the terms are at most `C m^|e|`. -/
theorem absVal_mvRealizeTerm_le {m C : ℝ≥0} (hX : ∀ i, absVal (X i) ≤ m) {f : L}
    (hf : ∀ e, absVal ((MvPowerSeries.coeff e (ψ f) : L) : HahnSeries ℝ κ) ≤ C) (e : σ →₀ ℕ) :
    absVal (mvRealizeTerm ψ X f e) ≤ C * m ^ e.degree := by
  rw [mvRealizeTerm, map_mul]
  exact mul_le_mul' (hf e) (absVal_prod_pow_le hX e)

/-- With bounded coefficients and `|X_i| ≤ m < 1`, the terms form a small family. -/
theorem isSmall_mvRealizeTerm [Finite σ] {m C : ℝ≥0} (hm : m < 1) (hX : ∀ i, absVal (X i) ≤ m)
    {f : L} (hf : ∀ e, absVal ((MvPowerSeries.coeff e (ψ f) : L) : HahnSeries ℝ κ) ≤ C) :
    IsSmall (mvRealizeTerm ψ X f) :=
  isSmall_of_le_mul_pow hm (absVal_mvRealizeTerm_le hX hf)

/-- **The realization does not increase absolute values** where `|coeff_e ψ(f)| m^|e| ≤ |f|`
and `|X_i| ≤ m`, the multi-index form of a flow that is norm-nonincreasing at `m`. -/
theorem absVal_mvRealize_le {m : ℝ≥0} (hX : ∀ i, absVal (X i) ≤ m) {f : L}
    (hnni : ∀ e, absVal ((MvPowerSeries.coeff e (ψ f) : L) : HahnSeries ℝ κ) * m ^ e.degree ≤
      absVal (f : HahnSeries ℝ κ)) :
    absVal (mvRealize ψ X f) ≤ absVal (f : HahnSeries ℝ κ) := by
  by_cases hs : IsSmall (mvRealizeTerm ψ X f)
  · rw [mvRealize_eq hs]
    refine absVal_hsum_le _ fun e => ?_
    rw [IsSmall.family_apply, mvRealizeTerm, map_mul]
    exact (mul_le_mul_of_nonneg_left (absVal_prod_pow_le hX e) zero_le).trans (hnni e)
  · rw [mvRealize, dite_eq_right hs, map_zero]
    exact zero_le

variable [Finite σ] {R : Subalgebra k L} {m : ℝ≥0}

/-- **The realization on a subalgebra.** If `|X_i| ≤ m < 1` and the coefficients of `ψ` on the
subalgebra `R` have size at most `1`, the realization `Q_X(f) = Σ_e coeff_e ψ(f) X^e` is a
`k`-algebra map on `R`. -/
noncomputable def mvSubalgebraRealize (ψ : L →ₐ[k] MvPowerSeries σ L)
    (hR : ∀ f ∈ R, ∀ e, absVal ((MvPowerSeries.coeff e (ψ f) : L) : HahnSeries ℝ κ) ≤ 1)
    (hm : m < 1) (hX : ∀ i, absVal (X i) ≤ m) : R →ₐ[k] HahnSeries ℝ κ where
  toFun x := mvRealize ψ X x
  map_one' := mvRealize_one
  map_mul' x y := mvRealize_mul_of (isSmall_mvRealizeTerm hm hX (hR x x.2))
    (isSmall_mvRealizeTerm hm hX (hR y y.2)) (isSmall_mvRealizeTerm hm hX (hR _ (x * y).2))
  map_zero' := mvRealize_zero
  map_add' x y := mvRealize_add_of (isSmall_mvRealizeTerm hm hX (hR x x.2))
    (isSmall_mvRealizeTerm hm hX (hR y y.2)) (isSmall_mvRealizeTerm hm hX (hR _ (x + y).2))
  commutes' c := mvRealize_algebraMap c

theorem mvSubalgebraRealize_apply
    (hR : ∀ f ∈ R, ∀ e, absVal ((MvPowerSeries.coeff e (ψ f) : L) : HahnSeries ℝ κ) ≤ 1)
    (hm : m < 1) (hX : ∀ i, absVal (X i) ≤ m) (x : R) :
    mvSubalgebraRealize ψ hR hm hX x = mvRealize ψ X x :=
  rfl

/-- **The realization moves each element by at most `m`.** If `ψ` has constant coefficient the
identity, `|X_i| ≤ m < 1` and the coefficients of `ψ(f)` have size at most `1`, then
`|Q_X(f) - f| ≤ m`. -/
theorem absVal_mvRealize_sub_le (hconst : ∀ f, MvPowerSeries.constantCoeff (ψ f) = f)
    (hm : m < 1) (hX : ∀ i, absVal (X i) ≤ m) {f : L}
    (hf : ∀ e, absVal ((MvPowerSeries.coeff e (ψ f) : L) : HahnSeries ℝ κ) ≤ 1) :
    absVal (mvRealize ψ X f - (f : HahnSeries ℝ κ)) ≤ m := by
  classical
  have hs := isSmall_mvRealizeTerm hm hX hf
  have hsub : mvRealize ψ X f - (f : HahnSeries ℝ κ) =
      (hs.family - HahnSeries.SummableFamily.single 0 (f : HahnSeries ℝ κ)).hsum := by
    rw [HahnSeries.SummableFamily.hsum_sub, HahnSeries.SummableFamily.hsum_single, mvRealize_eq hs]
  rw [hsub]
  refine absVal_hsum_le _ fun e => ?_
  rw [HahnSeries.SummableFamily.sub_apply, IsSmall.family_apply,
    HahnSeries.SummableFamily.single_toFun]
  rcases eq_or_ne e 0 with rfl | he
  · rw [Pi.single_eq_same, mvRealizeTerm_zero, hconst, sub_self, map_zero]
    exact zero_le
  · rw [Pi.single_eq_of_ne he, sub_zero]
    calc _ ≤ 1 * m ^ e.degree := absVal_mvRealizeTerm_le hX hf e
      _ ≤ m := by
        rw [one_mul]
        exact pow_le_of_le_one zero_le hm.le (mt (Finsupp.degree_eq_zero_iff e).1 he)

end Singularity.Charts
