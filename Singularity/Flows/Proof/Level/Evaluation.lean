/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.DeckDefs

/-!
# Values of power series at points of the open unit polydisc

This file is part F26-9a of item F26 of the plan for Statement F (issue #1434). It gives the
calculus of values of power series (`Singularity.Polydisc.HasValueAt`) at points of the open unit
polydisc of a spherically complete field, which the steps `TaylorDataProjectionSurjective` and
`ExistsTaylorData` of item F26 use.

A family `g` of elements of `P` tends to `0` (`Singularity.Polydisc.TendsToZero`) when for every
`ε > 0` only finitely many terms have absolute value at least `ε`. Over a spherically complete
field such a family has a sum (`Singularity.Polydisc.HasValuedSum`), and the sum can be computed
fibre by fibre along any map of the index set. A bounded series has a value at every point of the
open unit polydisc in finitely many variables, because its terms tend to `0`.

## Main definitions

* `Singularity.Polydisc.TendsToZero w g`: the family `g` tends to `0`.
* `Singularity.Polydisc.pointMonomial z u`: the value `z^u` of the monomial of exponent `u`.
* `Singularity.Polydisc.valueRingHom`: the values at a point of the open unit polydisc after a
  ring map into bounded series, as a ring map (part F26-9f).

## Main results

* `Singularity.Polydisc.TendsToZero.exists_hasValuedSum`: over a spherically complete field, a
  family tending to `0` has a sum.
* `Singularity.Polydisc.HasValuedSum.fibres`: the sum of a family tending to `0` is the sum of
  its sums over the fibres of a map.
* `Singularity.Polydisc.exists_hasValueAt`: a bounded series has a value at every point of the
  open unit polydisc.
* `Singularity.Polydisc.HasValueAt.valuation_le_unitNorm`: a value at a point of the closed unit
  polydisc is at most the sup norm.
* `Singularity.Polydisc.HasValueAt.mul`: the value of a product of bounded series is the product
  of the values.
* `Singularity.Polydisc.HasValueAt.valuation_sub_constantCoeff_le`: a value at a point of the
  polydisc of radius `r ≤ 1` is within `B r` of the constant term, for coefficients bounded by `B`
  (part F26-9f).
* `Singularity.Polydisc.HasValueAt.subst`: the value of `f(g)` at `z` is the value of `f` at the
  values of `g` at `z`, for integral `g` with constant terms `0`.
* `Singularity.Polydisc.valueAt_comp`: the value of the composition `f ∘ δ` at `a` is the value of
  `f` at `δ(a)`, for integral `δ` with constant terms in the open unit disc.
* `Singularity.Polydisc.HasValueAt.map` and `Singularity.Polydisc.unitNorm_map`: values and sup
  norms commute with isometric embeddings.

## Proof

For the existence of a sum, the partial sums over the finite sets `{i | ε ≤ |g i|}` are centres
of a nested family of balls of radius `ε`, and a common point is the sum. For the fibres, the sum
and each fibre sum differ from the finite sums over `{i | ε / 2 ≤ |g i|}` by at most `ε / 2`, by
the strong triangle inequality. A product is the sum of the family `a_v z^v b_u z^u` grouped by
`v` and by `v + u`. For a substitution, the family `a_v (g^v)_u z^u` tends to `0`, since
`(g^v)_u = 0` unless `|v| ≤ |u|`, and it is grouped by `v` and by `u`. For a composition the
constant terms need not vanish, so the family is weighted instead: if `s < 1` bounds the constant
terms of `δ` and `s^2` bounds the coordinates of `a`, then `|(δ^v)_u| s^|u| ≤ s^|v|`, and the
family `f_v (δ^v)_u a^u` tends to `0`.
-/

open MvPowerSeries NNReal

noncomputable section

namespace Singularity

namespace Polydisc

section Sum

variable {P ι κ : Type*} [Field P] {w : Valuation P ℝ≥0}

variable (w) in
/-- The family `g` tends to `0` for the absolute value `w`: for every `ε > 0` only finitely many
terms have absolute value at least `ε`. -/
def TendsToZero (g : ι → P) : Prop :=
  ∀ ε : ℝ≥0, 0 < ε → {i | ε ≤ w (g i)}.Finite

/-- A family dominated by a family tending to `0` tends to `0`. -/
theorem TendsToZero.mono {g g' : ι → P} (hg : TendsToZero w g) (h : ∀ i, w (g' i) ≤ w (g i)) :
    TendsToZero w g' := fun ε hε =>
  (hg ε hε).subset fun i hi => le_trans hi (h i)

/-- A family bounded by `C r^(d i)` with `r < 1` tends to `0` when the sets `{i | d i ≤ N}` are
finite. -/
theorem tendsToZero_of_le_pow {g : ι → P} (d : ι → ℕ) (hd : ∀ N, {i | d i ≤ N}.Finite)
    {C r : ℝ≥0} (hr : r < 1) (h : ∀ i, w (g i) ≤ C * r ^ d i) : TendsToZero w g := by
  intro ε hε
  obtain ⟨N, hN⟩ : ∃ N : ℕ, C * r ^ N < ε := by
    by_cases hC : C = 0
    · exact ⟨0, by simp [hC, hε]⟩
    have hC' : 0 < C := pos_iff_ne_zero.2 hC
    obtain ⟨N, hN⟩ := NNReal.exists_pow_lt_of_lt_one (div_pos hε hC') hr
    refine ⟨N, ?_⟩
    calc C * r ^ N < C * (ε / C) := mul_lt_mul_of_pos_left hN hC'
      _ = ε := by rw [mul_div_assoc', mul_div_cancel_left₀ _ hC]
  refine (hd N).subset fun i hi => ?_
  by_contra hlt
  have hle : N ≤ d i := (not_le.1 hlt).le
  have : w (g i) ≤ C * r ^ N :=
    (h i).trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one zero_le hr.le hle) zero_le)
  exact absurd ((show ε ≤ w (g i) from hi).trans this) (not_le.2 hN)

/-- A sum of terms of absolute value at most `C` has absolute value at most `C`. -/
theorem HasValuedSum.valuation_le {g : ι → P} {y : P} (h : HasValuedSum w g y) {C : ℝ≥0}
    (hC : ∀ i, w (g i) ≤ C) : w y ≤ C := by
  by_contra hlt
  have hlt : C < w y := not_le.1 hlt
  obtain ⟨S, hS⟩ := h (w y) (lt_of_le_of_lt zero_le hlt)
  have h1 := hS S subset_rfl
  have h2 : w (∑ i ∈ S, g i) ≤ C := w.map_sum_le fun i _ => hC i
  have h3 : w y ≤ max (w (y - ∑ i ∈ S, g i)) (w (∑ i ∈ S, g i)) := by
    simpa using w.map_add (y - ∑ i ∈ S, g i) (∑ i ∈ S, g i)
  exact absurd (h3.trans_lt (max_lt h1 (h2.trans_lt hlt))) (lt_irrefl _)

/-- A family vanishing outside a finite set `S` has the sum of its terms over `S` as sum. -/
theorem hasValuedSum_of_support_subset {g : ι → P} (S : Finset ι) (h : ∀ i ∉ S, g i = 0) :
    HasValuedSum w g (∑ i ∈ S, g i) := by
  intro ε hε
  refine ⟨S, fun T hT => ?_⟩
  rw [Finset.sum_subset hT fun i _ hi => h i hi, sub_self, map_zero]
  exact hε

/-- Sums add. -/
theorem HasValuedSum.add {g g' : ι → P} {y y' : P} (h : HasValuedSum w g y)
    (h' : HasValuedSum w g' y') : HasValuedSum w (fun i => g i + g' i) (y + y') := by
  classical
  intro ε hε
  obtain ⟨S, hS⟩ := h ε hε
  obtain ⟨S', hS'⟩ := h' ε hε
  refine ⟨S ∪ S', fun T hT => ?_⟩
  have e : y + y' - ∑ i ∈ T, (g i + g' i) = (y - ∑ i ∈ T, g i) + (y' - ∑ i ∈ T, g' i) := by
    rw [Finset.sum_add_distrib]
    ring
  rw [e]
  exact (w.map_add _ _).trans_lt (max_lt (hS T (Finset.subset_union_left.trans hT))
    (hS' T (Finset.subset_union_right.trans hT)))

/-- Sums change sign with the family. -/
theorem HasValuedSum.neg {g : ι → P} {y : P} (h : HasValuedSum w g y) :
    HasValuedSum w (fun i => -g i) (-y) := by
  intro ε hε
  obtain ⟨S, hS⟩ := h ε hε
  refine ⟨S, fun T hT => ?_⟩
  have e : -y - ∑ i ∈ T, -g i = -(y - ∑ i ∈ T, g i) := by
    rw [Finset.sum_neg_distrib]
    ring
  rw [e, Valuation.map_neg]
  exact hS T hT

/-- Sums subtract. -/
theorem HasValuedSum.sub {g g' : ι → P} {y y' : P} (h : HasValuedSum w g y)
    (h' : HasValuedSum w g' y') : HasValuedSum w (fun i => g i - g' i) (y - y') := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

/-- Sums are linear over constants. -/
theorem HasValuedSum.mul_left {g : ι → P} {y : P} (h : HasValuedSum w g y) (c : P) :
    HasValuedSum w (fun i => c * g i) (c * y) := by
  by_cases hc : c = 0
  · subst hc
    have := hasValuedSum_of_support_subset (w := w) (g := fun i => (0 : P) * g i) ∅
      fun i _ => zero_mul _
    simpa using this
  have hc' : 0 < w c := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hc)
  intro ε hε
  obtain ⟨S, hS⟩ := h (ε / w c) (div_pos hε hc')
  refine ⟨S, fun T hT => ?_⟩
  have e : c * y - ∑ i ∈ T, c * g i = c * (y - ∑ i ∈ T, g i) := by
    rw [← Finset.mul_sum, mul_sub]
  rw [e, map_mul]
  calc w c * w (y - ∑ i ∈ T, g i) < w c * (ε / w c) := mul_lt_mul_of_pos_left (hS T hT) hc'
    _ = ε := by rw [mul_div_assoc', mul_div_cancel_left₀ _ hc'.ne']

/-- Sums are linear over constants, on the right. -/
theorem HasValuedSum.mul_right {g : ι → P} {y : P} (h : HasValuedSum w g y) (c : P) :
    HasValuedSum w (fun i => g i * c) (y * c) := by
  simpa only [mul_comm _ c] using h.mul_left c

/-- Sums of equal families are equal. -/
theorem HasValuedSum.congr {g g' : ι → P} {y : P} (h : HasValuedSum w g y)
    (e : ∀ i, g i = g' i) : HasValuedSum w g' y :=
  funext e ▸ h

/-- Removing the terms over a finite set `S` from a sum leaves a sum of absolute value at most
every bound of the remaining terms. -/
theorem HasValuedSum.valuation_sub_sum_le {g : ι → P} {y : P} (h : HasValuedSum w g y)
    (S : Finset ι) {C : ℝ≥0} (hC : ∀ i ∉ S, w (g i) ≤ C) : w (y - ∑ i ∈ S, g i) ≤ C := by
  classical
  have h' := h.sub (hasValuedSum_of_support_subset (w := w)
    (g := fun i => if i ∈ S then g i else 0) S fun i hi => ite_eq_right hi)
  simp only [Finset.sum_ite_mem, Finset.inter_self] at h'
  refine h'.valuation_le fun i => ?_
  by_cases hi : i ∈ S
  · simp [hi]
  · simpa [hi] using hC i hi

/-- **Sums exist.** Over a spherically complete field, a family tending to `0` has a sum. -/
theorem TendsToZero.exists_hasValuedSum (hsc : IsSphericallyComplete w) {g : ι → P}
    (hg : TendsToZero w g) : ∃ y, HasValuedSum w g y := by
  classical
  let S : {ε : ℝ≥0 // 0 < ε} → Finset ι := fun ε => (hg ε ε.2).toFinset
  have hS : ∀ ε i, i ∈ S ε ↔ (ε : ℝ≥0) ≤ w (g i) := fun ε i => by
    simp only [S, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  have key : ∀ ε (T : Finset ι), S ε ⊆ T →
      w (∑ i ∈ T, g i - ∑ i ∈ S ε, g i) ≤ ε := by
    intro ε T hT
    rw [← Finset.sum_sdiff_eq_sub hT]
    refine w.map_sum_le fun i hi => ?_
    have hi' : i ∉ S ε := (Finset.mem_sdiff.1 hi).2
    rw [hS] at hi'
    exact (not_le.1 hi').le
  obtain ⟨x, hx⟩ := hsc.exists_forall (fun ε => ∑ i ∈ S ε, g i) (fun ε => (ε : ℝ≥0))
    fun ε ε' => by
      rcases le_total (ε : ℝ≥0) ε' with h | h
      · have hsub : S ε' ⊆ S ε := fun i hi => (hS _ _).2 (h.trans ((hS _ _).1 hi))
        exact (key ε' _ hsub).trans (le_max_right _ _)
      · have hsub : S ε ⊆ S ε' := fun i hi => (hS _ _).2 (h.trans ((hS _ _).1 hi))
        rw [Valuation.map_sub_swap]
        exact (key ε _ hsub).trans (le_max_left _ _)
  refine ⟨x, fun ε hε => ⟨S ⟨ε / 2, half_pos hε⟩, fun T hT => ?_⟩⟩
  have h1 := hx ⟨ε / 2, half_pos hε⟩
  have h2 := key ⟨ε / 2, half_pos hε⟩ T hT
  rw [show x - ∑ i ∈ T, g i = (x - ∑ i ∈ S ⟨ε / 2, half_pos hε⟩, g i) -
    (∑ i ∈ T, g i - ∑ i ∈ S ⟨ε / 2, half_pos hε⟩, g i) by ring]
  exact Valuation.map_sub_lt _ (h1.trans_lt (half_lt_self hε)) (h2.trans_lt (half_lt_self hε))

/-- **Sums over fibres.** The sum of a family tending to `0` is the sum of its sums over the
fibres of a map `π`. -/
theorem HasValuedSum.fibres [DecidableEq κ] {g : ι → P} {y : P} (hy : HasValuedSum w g y) (hg : TendsToZero w g)
    (π : ι → κ) {s : κ → P}
    (hs : ∀ k, HasValuedSum w (fun i => if π i = k then g i else 0) (s k)) :
    HasValuedSum w s y := by
  classical
  intro ε hε
  set S := (hg (ε / 2) (half_pos hε)).toFinset
  have hS : ∀ i, i ∉ S → w (g i) ≤ ε / 2 := fun i hi => by
    simp only [S, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_le] at hi
    exact hi.le
  refine ⟨S.image π, fun T hT => ?_⟩
  have h1 : w (y - ∑ i ∈ S, g i) ≤ ε / 2 := hy.valuation_sub_sum_le S hS
  have h2 : ∀ k, w (s k - ∑ i ∈ S with π i = k, g i) ≤ ε / 2 := by
    intro k
    have := (hs k).valuation_sub_sum_le S (C := ε / 2) fun i hi => by
      by_cases h : π i = k
      · simpa [h] using hS i hi
      · simp [h]
    beta_reduce at this
    rwa [← Finset.sum_filter] at this
  have hsum : ∑ k ∈ T, ∑ i ∈ S with π i = k, g i = ∑ i ∈ S, g i :=
    Finset.sum_fiberwise_of_maps_to (fun i hi => hT (Finset.mem_image_of_mem π hi)) g
  have e : y - ∑ k ∈ T, s k =
      (y - ∑ i ∈ S, g i) - ∑ k ∈ T, (s k - ∑ i ∈ S with π i = k, g i) := by
    rw [Finset.sum_sub_distrib, hsum]
    ring
  rw [e]
  refine (w.map_sub _ _).trans_lt (max_lt (h1.trans_lt (half_lt_self hε)) ?_)
  exact (w.map_sum_le fun k _ => h2 k).trans_lt (half_lt_self hε)

/-- A family vanishing outside the image of an injective map `e` has the sum of `g ∘ e`. -/
theorem HasValuedSum.of_comp {e : κ → ι} (he : Function.Injective e) {g : ι → P}
    (hg : ∀ i, i ∉ Set.range e → g i = 0) {y : P} (h : HasValuedSum w (g ∘ e) y) :
    HasValuedSum w g y := by
  classical
  intro ε hε
  obtain ⟨S, hS⟩ := h ε hε
  refine ⟨S.map ⟨e, he⟩, fun T hT => ?_⟩
  have := hS (T.preimage e he.injOn) fun k hk => by
    rw [Finset.mem_preimage]
    exact hT (Finset.mem_map_of_mem _ hk)
  simp only [Function.comp_apply] at this
  rwa [Finset.sum_preimage e T he.injOn g fun i _ hi => hg i hi] at this

/-- **Fubini.** The sum of a family on `ι × κ` tending to `0` is the sum over `i` of the sums
over `k`. -/
theorem HasValuedSum.prod_fst {g : ι × κ → P} {y : P} (hy : HasValuedSum w g y)
    (hg : TendsToZero w g) {s : ι → P} (hs : ∀ i, HasValuedSum w (fun k => g (i, k)) (s i)) :
    HasValuedSum w s y := by
  classical
  refine hy.fibres hg Prod.fst fun i => HasValuedSum.of_comp (e := fun k => (i, k))
    (fun k k' h => (Prod.mk.inj h).2) ?_ ?_
  · rintro ⟨i', k⟩ h
    have : i' ≠ i := fun h' => h ⟨k, by rw [h']⟩
    simp [this]
  · simpa [Function.comp_def] using hs i

/-- **Fubini.** The sum of a family on `ι × κ` tending to `0` is the sum over `k` of the sums
over `i`. -/
theorem HasValuedSum.prod_snd {g : ι × κ → P} {y : P} (hy : HasValuedSum w g y)
    (hg : TendsToZero w g) {s : κ → P} (hs : ∀ k, HasValuedSum w (fun i => g (i, k)) (s k)) :
    HasValuedSum w s y := by
  classical
  refine hy.fibres hg Prod.snd fun k => HasValuedSum.of_comp (e := fun i => (i, k))
    (fun i i' h => (Prod.mk.inj h).1) ?_ ?_
  · rintro ⟨i, k'⟩ h
    have : k' ≠ k := fun h' => h ⟨i, by rw [h']⟩
    simp [this]
  · simpa [Function.comp_def] using hs k

end Sum

section Coeff

variable {P σ σ' : Type*} [Field P] {w : Valuation P ℝ≥0}

/-- A bounded series has coefficients of bounded absolute value. -/
theorem IsUnitBounded.exists_le {f : MvPowerSeries σ P} (hf : IsUnitBounded w f) :
    ∃ C : ℝ≥0, ∀ u, w (coeff u f) ≤ C := by
  obtain ⟨M, hM⟩ := hf
  refine ⟨⟨max M 0, le_max_right _ _⟩, fun u => ?_⟩
  have := hM u
  rw [gaussTerm_one] at this
  exact NNReal.coe_le_coe.1 (this.trans (le_max_left _ _))

/-- A series with coefficients of bounded absolute value is bounded. -/
theorem isUnitBounded_of_le {f : MvPowerSeries σ P} {C : ℝ≥0} (h : ∀ u, w (coeff u f) ≤ C) :
    IsUnitBounded w f :=
  ⟨C, fun u => by rw [gaussTerm_one]; exact_mod_cast h u⟩

/-- A series with integral coefficients is bounded. -/
theorem HasIntegralCoeffs.isUnitBounded {f : MvPowerSeries σ P} (hf : HasIntegralCoeffs w f) :
    IsUnitBounded w f :=
  isUnitBounded_of_le hf

/-- Every coefficient of a bounded series is at most its sup norm. -/
theorem IsUnitBounded.valuation_coeff_le {f : MvPowerSeries σ P} (hf : IsUnitBounded w f)
    (u : σ →₀ ℕ) : (w (coeff u f) : ℝ) ≤ unitNorm w f := by
  have := hf.gaussTerm_le u
  rwa [gaussTerm_one] at this

/-- The sup norm of a bounded series is nonnegative. -/
theorem IsUnitBounded.unitNorm_nonneg {f : MvPowerSeries σ P} (hf : IsUnitBounded w f) :
    0 ≤ unitNorm w f :=
  le_trans (by positivity) (hf.valuation_coeff_le 0)

/-- The sup norm is at most every nonnegative bound of the coefficients. -/
theorem unitNorm_le_of_forall_le {f : MvPowerSeries σ P} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ u, (w (coeff u f) : ℝ) ≤ M) : unitNorm w f ≤ M :=
  gaussNorm_le_of_forall_le hM fun u => by rw [gaussTerm_one]; exact h u

/-- The coefficients of a product are bounded by the products of the bounds. -/
theorem valuation_coeff_mul_le {f g : MvPowerSeries σ P} {C C' : ℝ≥0}
    (hf : ∀ u, w (coeff u f) ≤ C) (hg : ∀ u, w (coeff u g) ≤ C') (u : σ →₀ ℕ) :
    w (coeff u (f * g)) ≤ C * C' := by
  classical
  rw [coeff_mul]
  exact w.map_sum_le fun x _ => by
    rw [map_mul]
    exact mul_le_mul (hf _) (hg _) zero_le zero_le

/-- Products of bounded series are bounded. -/
theorem IsUnitBounded.mul {f g : MvPowerSeries σ P} (hf : IsUnitBounded w f)
    (hg : IsUnitBounded w g) : IsUnitBounded w (f * g) := by
  obtain ⟨C, hC⟩ := hf.exists_le
  obtain ⟨C', hC'⟩ := hg.exists_le
  exact isUnitBounded_of_le (valuation_coeff_mul_le hC hC')

/-- Products of series with integral coefficients have integral coefficients. -/
theorem HasIntegralCoeffs.mul {f g : MvPowerSeries σ P} (hf : HasIntegralCoeffs w f)
    (hg : HasIntegralCoeffs w g) : HasIntegralCoeffs w (f * g) := fun u => by
  simpa using valuation_coeff_mul_le hf hg u

/-- The series `1` has integral coefficients. -/
theorem HasIntegralCoeffs.one : HasIntegralCoeffs w (1 : MvPowerSeries σ P) := fun u => by
  classical
  rw [coeff_one]
  split_ifs <;> simp

/-- Finite products of series with integral coefficients have integral coefficients. -/
theorem HasIntegralCoeffs.prod {ι : Type*} (s : Finset ι) {f : ι → MvPowerSeries σ P}
    (hf : ∀ i ∈ s, HasIntegralCoeffs w (f i)) : HasIntegralCoeffs w (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HasIntegralCoeffs.one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Powers of series with integral coefficients have integral coefficients. -/
theorem HasIntegralCoeffs.pow {f : MvPowerSeries σ P} (hf : HasIntegralCoeffs w f) (n : ℕ) :
    HasIntegralCoeffs w (f ^ n) := by
  simpa using HasIntegralCoeffs.prod (Finset.range n) fun _ _ => hf

/-- The monomials `g^v` of a family of series with integral coefficients have integral
coefficients. -/
theorem HasIntegralCoeffs.finsuppProd {g : σ → MvPowerSeries σ' P}
    (hg : ∀ i, HasIntegralCoeffs w (g i)) (v : σ →₀ ℕ) :
    HasIntegralCoeffs w (v.prod fun i e => g i ^ e) :=
  HasIntegralCoeffs.prod _ fun i _ => (hg i).pow _

end Coeff

section Order

variable {P σ σ' : Type*} [Field P]

/-- The coefficients of a product vanish below the sum of the orders. -/
theorem coeff_mul_eq_zero_of_degree_lt {f g : MvPowerSeries σ P} {m n : ℕ}
    (hf : ∀ u : σ →₀ ℕ, u.degree < m → coeff u f = 0)
    (hg : ∀ u : σ →₀ ℕ, u.degree < n → coeff u g = 0) (u : σ →₀ ℕ) (hu : u.degree < m + n) :
    coeff u (f * g) = 0 := by
  classical
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have hdeg : x.1.degree + x.2.degree = u.degree := by rw [← hx, map_add]
  by_cases h1 : x.1.degree < m
  · rw [hf _ h1, zero_mul]
  · rw [hg _ (by omega), mul_zero]

/-- The coefficients of the monomial `g^v` vanish below the degree of `v`, when the `g_i` have
constant terms `0`. -/
theorem coeff_finsuppProd_eq_zero {g : σ → MvPowerSeries σ' P}
    (hg : ∀ i, constantCoeff (g i) = 0) (v : σ →₀ ℕ) (u : σ' →₀ ℕ) (hu : u.degree < v.degree) :
    coeff u (v.prod fun i e => g i ^ e) = 0 := by
  classical
  have hX : ∀ i, ∀ u : σ' →₀ ℕ, u.degree < 1 → coeff u (g i) = 0 := fun i u hu => by
    have : u = 0 := (Finsupp.degree_eq_zero_iff u).1 (by omega)
    rw [this, coeff_zero_eq_constantCoeff_apply, hg i]
  have hpow : ∀ i n, ∀ u : σ' →₀ ℕ, u.degree < n → coeff u (g i ^ n) = 0 := by
    intro i n
    induction n with
    | zero => intro u hu; omega
    | succ n ih =>
      intro u hu
      rw [pow_succ]
      exact coeff_mul_eq_zero_of_degree_lt ih (hX i) u hu
  have hprod : ∀ s : Finset σ, ∀ u : σ' →₀ ℕ, u.degree < ∑ i ∈ s, v i →
      coeff u (∏ i ∈ s, g i ^ v i) = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro u hu; simp at hu
    | insert a s ha ih =>
      intro u hu
      rw [Finset.prod_insert ha]
      rw [Finset.sum_insert ha] at hu
      exact coeff_mul_eq_zero_of_degree_lt (hpow a (v a)) ih u hu
  exact hprod v.support u (by rwa [← Finsupp.degree_apply])

end Order

section Weighted

variable {P σ σ' : Type*} [Field P] {w : Valuation P ℝ≥0}

/-- The weighted coefficient bounds `|a_u| s^|u| ≤ A` multiply. -/
theorem valuation_coeff_mul_pow_le {f g : MvPowerSeries σ P} {s A B : ℝ≥0}
    (hf : ∀ u, w (coeff u f) * s ^ u.degree ≤ A) (hg : ∀ u, w (coeff u g) * s ^ u.degree ≤ B)
    (u : σ →₀ ℕ) : w (coeff u (f * g)) * s ^ u.degree ≤ A * B := by
  classical
  rcases eq_or_ne (s ^ u.degree) 0 with hs | hs
  · rw [hs, mul_zero]
    exact zero_le
  have hs' : 0 < s ^ u.degree := pos_iff_ne_zero.2 hs
  rw [← le_div_iff₀ hs', coeff_mul]
  refine w.map_sum_le fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [le_div_iff₀ hs', map_mul, ← hx, map_add, pow_add]
  calc w (coeff x.1 f) * w (coeff x.2 g) * (s ^ x.1.degree * s ^ x.2.degree) =
        (w (coeff x.1 f) * s ^ x.1.degree) * (w (coeff x.2 g) * s ^ x.2.degree) := by ring
    _ ≤ A * B := mul_le_mul (hf _) (hg _) zero_le zero_le

/-- The weighted coefficient bound of `1`. -/
theorem valuation_coeff_one_mul_pow_le (s : ℝ≥0) (u : σ →₀ ℕ) :
    w (coeff u (1 : MvPowerSeries σ P)) * s ^ u.degree ≤ 1 := by
  classical
  rw [coeff_one]
  split_ifs with h
  · simp [h]
  · simp

/-- The weighted coefficient bounds of a finite product. -/
theorem valuation_coeff_prod_mul_pow_le {ι : Type*} (T : Finset ι) {f : ι → MvPowerSeries σ P}
    {s : ℝ≥0} {A : ι → ℝ≥0} (hf : ∀ i ∈ T, ∀ u, w (coeff u (f i)) * s ^ u.degree ≤ A i)
    (u : σ →₀ ℕ) : w (coeff u (∏ i ∈ T, f i)) * s ^ u.degree ≤ ∏ i ∈ T, A i := by
  classical
  induction T using Finset.induction_on generalizing u with
  | empty => simpa using valuation_coeff_one_mul_pow_le (w := w) s u
  | insert a T ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact valuation_coeff_mul_pow_le (hf a (Finset.mem_insert_self a T))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)) u

/-- The weighted coefficient bounds of a monomial `g^v` in a family `g` with `|g_{i,u}| s^|u| ≤ s`
are `s^|v|`. -/
theorem valuation_coeff_finsuppProd_mul_pow_le {g : σ → MvPowerSeries σ' P} {s : ℝ≥0}
    (hg : ∀ i u, w (coeff u (g i)) * s ^ u.degree ≤ s) (v : σ →₀ ℕ) (u : σ' →₀ ℕ) :
    w (coeff u (v.prod fun i e => g i ^ e)) * s ^ u.degree ≤ s ^ v.degree := by
  classical
  have := valuation_coeff_prod_mul_pow_le v.support (f := fun i => g i ^ v i)
    (A := fun i => s ^ v i) (fun i _ u => by
      simpa using valuation_coeff_prod_mul_pow_le (Finset.range (v i)) (f := fun _ => g i)
        (A := fun _ => s) (fun _ _ => hg i) u) u
  rwa [Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_apply] at this

/-- A family with integral coefficients and constant terms of absolute value at most `s ≤ 1` has
the weighted coefficient bound `|g_{i,u}| s^|u| ≤ s`. -/
theorem valuation_coeff_mul_pow_le_of_integral {g : MvPowerSeries σ P} {s : ℝ≥0} (hs : s ≤ 1)
    (hg : HasIntegralCoeffs w g) (hg0 : w (constantCoeff g) ≤ s) (u : σ →₀ ℕ) :
    w (coeff u g) * s ^ u.degree ≤ s := by
  rcases eq_or_ne u 0 with rfl | hu
  · simpa using hg0
  · have hd : 1 ≤ u.degree := by
      rw [Nat.one_le_iff_ne_zero]
      exact fun h => hu ((Finsupp.degree_eq_zero_iff u).1 h)
    calc w (coeff u g) * s ^ u.degree ≤ 1 * s ^ 1 :=
          mul_le_mul (hg u) (pow_le_pow_of_le_one zero_le hs hd) zero_le zero_le_one
      _ = s := by rw [one_mul, pow_one]

end Weighted

section Value

variable {P σ σ' : Type*} [Field P] {w : Valuation P ℝ≥0}

/-- The value `z^u = ∏_i z_i^(u_i)` of the monomial of exponent `u` at the point `z`. -/
def pointMonomial (z : σ → P) (u : σ →₀ ℕ) : P :=
  u.prod fun i e => z i ^ e

/-- A value is a sum of the terms `a_u z^u`. -/
theorem hasValueAt_iff_hasValuedSum {z : σ → P} {f : MvPowerSeries σ P} {y : P} :
    HasValueAt w z f y ↔ HasValuedSum w (fun u => coeff u f * pointMonomial z u) y :=
  Iff.rfl

theorem pointMonomial_add [DecidableEq σ] (z : σ → P) (u v : σ →₀ ℕ) :
    pointMonomial z (u + v) = pointMonomial z u * pointMonomial z v :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _

/-- The monomial values at a point of the polydisc of radius `r` are bounded by `r^|u|`. -/
theorem valuation_pointMonomial_le {z : σ → P} {r : ℝ≥0} (hz : ∀ i, w (z i) ≤ r)
    (u : σ →₀ ℕ) : w (pointMonomial z u) ≤ r ^ u.degree := by
  rw [pointMonomial, Finsupp.prod, map_prod, Finsupp.degree_apply,
    ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod fun i _ => ?_
  rw [map_pow]
  exact pow_le_pow_left₀ zero_le (hz i) _

/-- A point of the open unit polydisc in finitely many variables lies in a polydisc of radius
`r < 1`. -/
theorem InOpenUnitPolydisc.exists_le [Fintype σ] {z : σ → P} (hz : InOpenUnitPolydisc w z) :
    ∃ r : ℝ≥0, r < 1 ∧ ∀ i, w (z i) ≤ r :=
  ⟨Finset.univ.sup fun i => w (z i), (Finset.sup_lt_iff (by simp)).2 fun i _ => hz i,
    fun i => Finset.le_sup (f := fun i => w (z i)) (Finset.mem_univ i)⟩

/-- The terms `a_u z^u` of a bounded series at a point of the open unit polydisc tend to `0`. -/
theorem tendsToZero_terms [Fintype σ] {f : MvPowerSeries σ P} (hf : IsUnitBounded w f)
    {z : σ → P} (hz : InOpenUnitPolydisc w z) :
    TendsToZero w fun u => coeff u f * pointMonomial z u := by
  obtain ⟨C, hC⟩ := hf.exists_le
  obtain ⟨r, hr, hzr⟩ := hz.exists_le
  refine tendsToZero_of_le_pow (fun u => u.degree) Finsupp.finite_of_degree_le hr (C := C)
    fun u => ?_
  rw [map_mul]
  exact mul_le_mul (hC u) (valuation_pointMonomial_le hzr u) zero_le zero_le

/-- **Values exist.** Over a spherically complete field, a bounded series has a value at every
point of the open unit polydisc. -/
theorem exists_hasValueAt [Fintype σ] (hsc : IsSphericallyComplete w) {f : MvPowerSeries σ P}
    (hf : IsUnitBounded w f) {z : σ → P} (hz : InOpenUnitPolydisc w z) :
    ∃ y, HasValueAt w z f y :=
  (tendsToZero_terms hf hz).exists_hasValuedSum hsc

/-- A value of a bounded series at a point of the closed unit polydisc is at most its sup norm. -/
theorem HasValueAt.valuation_le_unitNorm {f : MvPowerSeries σ P} (hf : IsUnitBounded w f)
    {z : σ → P} (hz : ∀ i, w (z i) ≤ 1) {y : P} (h : HasValueAt w z f y) :
    (w y : ℝ) ≤ unitNorm w f := by
  have := (hasValueAt_iff_hasValuedSum.1 h).valuation_le (C := ⟨unitNorm w f, hf.unitNorm_nonneg⟩)
    fun u => by
      refine NNReal.coe_le_coe.1 ?_
      show ((w (coeff u f * pointMonomial z u) : ℝ≥0) : ℝ) ≤ unitNorm w f
      have h1 := valuation_pointMonomial_le hz u
      rw [one_pow] at h1
      rw [map_mul, NNReal.coe_mul]
      calc (w (coeff u f) : ℝ) * w (pointMonomial z u) ≤ unitNorm w f * 1 :=
            mul_le_mul (hf.valuation_coeff_le u) (NNReal.coe_le_coe.2 h1) (by positivity)
              hf.unitNorm_nonneg
        _ = unitNorm w f := mul_one _
  exact NNReal.coe_le_coe.2 this

/-- A value at a point of the polydisc of radius `r ≤ 1` of a series with integral coefficients
and constant term `0` has absolute value at most `r`. -/
theorem HasValueAt.valuation_le_of_constantCoeff_eq_zero {f : MvPowerSeries σ P}
    (hf : HasIntegralCoeffs w f) (hf0 : constantCoeff f = 0) {z : σ → P} {r : ℝ≥0} (hr : r ≤ 1)
    (hz : ∀ i, w (z i) ≤ r) {y : P} (h : HasValueAt w z f y) : w y ≤ r := by
  refine (hasValueAt_iff_hasValuedSum.1 h).valuation_le fun u => ?_
  by_cases hu : u = 0
  · rw [hu, coeff_zero_eq_constantCoeff_apply, hf0, zero_mul, map_zero]
    exact zero_le
  rw [map_mul]
  have hdeg : 1 ≤ u.degree := by
    by_contra h0
    exact hu ((Finsupp.degree_eq_zero_iff u).1 (by omega))
  calc w (coeff u f) * w (pointMonomial z u) ≤ 1 * r ^ u.degree :=
        mul_le_mul (hf u) (valuation_pointMonomial_le hz u) zero_le zero_le_one
    _ ≤ r := by rw [one_mul]; simpa using pow_le_pow_of_le_one zero_le hr hdeg

/-- **Products.** The value of a product of bounded series at a point of the open unit polydisc
is the product of the values. -/
theorem HasValueAt.mul [Fintype σ] (hsc : IsSphericallyComplete w) {f g : MvPowerSeries σ P}
    (hf : IsUnitBounded w f) (hg : IsUnitBounded w g) {z : σ → P} (hz : InOpenUnitPolydisc w z)
    {y y' : P} (hfy : HasValueAt w z f y) (hgy : HasValueAt w z g y') :
    HasValueAt w z (f * g) (y * y') := by
  classical
  obtain ⟨C, hC⟩ := hf.exists_le
  obtain ⟨C', hC'⟩ := hg.exists_le
  obtain ⟨r, hr, hzr⟩ := hz.exists_le
  let h : (σ →₀ ℕ) × (σ →₀ ℕ) → P := fun x =>
    (coeff x.1 f * pointMonomial z x.1) * (coeff x.2 g * pointMonomial z x.2)
  have hh : TendsToZero w h := by
    refine tendsToZero_of_le_pow (fun x => x.1.degree + x.2.degree) (fun N => ?_) hr
      (C := C * C') fun x => ?_
    · exact ((Finsupp.finite_of_degree_le N).prod (Finsupp.finite_of_degree_le N)).subset
        fun x hx => ⟨le_trans (Nat.le_add_right _ _) hx, le_trans (Nat.le_add_left _ _) hx⟩
    · show w ((coeff x.1 f * pointMonomial z x.1) * (coeff x.2 g * pointMonomial z x.2)) ≤ _
      rw [map_mul, map_mul, map_mul, pow_add]
      calc w (coeff x.1 f) * w (pointMonomial z x.1) * (w (coeff x.2 g) * w (pointMonomial z x.2))
          ≤ (C * r ^ x.1.degree) * (C' * r ^ x.2.degree) :=
            mul_le_mul (mul_le_mul (hC _) (valuation_pointMonomial_le hzr _) zero_le zero_le)
              (mul_le_mul (hC' _) (valuation_pointMonomial_le hzr _) zero_le zero_le) zero_le
              zero_le
        _ = C * C' * (r ^ x.1.degree * r ^ x.2.degree) := by ring
  obtain ⟨Y, hY⟩ := hh.exists_hasValuedSum hsc
  have h1 : HasValuedSum w (fun v => coeff v f * pointMonomial z v * y') Y :=
    hY.prod_fst hh fun v => (hasValueAt_iff_hasValuedSum.1 hgy).mul_left _
  have hYe : Y = y * y' := h1.unique ((hasValueAt_iff_hasValuedSum.1 hfy).mul_right y')
  subst hYe
  refine hasValueAt_iff_hasValuedSum.2 (hY.fibres hh (fun x => x.1 + x.2) fun u => ?_)
  have hsupp : ∀ x ∉ Finset.HasAntidiagonal.antidiagonal u, (if x.1 + x.2 = u then h x else 0) = 0 :=
    fun x hx => ite_eq_right (by rwa [Finset.HasAntidiagonal.mem_antidiagonal] at hx)
  convert hasValuedSum_of_support_subset (w := w) _ hsupp using 1
  rw [coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [ite_eq_left hx]
  show coeff x.1 f * coeff x.2 g * pointMonomial z u =
    (coeff x.1 f * pointMonomial z x.1) * (coeff x.2 g * pointMonomial z x.2)
  rw [← hx, pointMonomial_add]
  ring

/-- **Finite products.** The value of a finite product of series with integral coefficients at a
point of the open unit polydisc is the product of the values. -/
theorem HasValueAt.prod [Fintype σ] (hsc : IsSphericallyComplete w) {ι : Type*} (s : Finset ι)
    {f : ι → MvPowerSeries σ P} (hf : ∀ i ∈ s, HasIntegralCoeffs w (f i)) {z : σ → P}
    (hz : InOpenUnitPolydisc w z) {y : ι → P} (h : ∀ i ∈ s, HasValueAt w z (f i) (y i)) :
    HasValueAt w z (∏ i ∈ s, f i) (∏ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasValueAt_C (w := w) z (1 : P)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact HasValueAt.mul hsc (hf a (Finset.mem_insert_self a s)).isUnitBounded
      (HasIntegralCoeffs.prod s fun i hi => hf i (Finset.mem_insert_of_mem hi)).isUnitBounded hz
      (h a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- **Powers.** The value of a power of a series with integral coefficients is the power of the
value. -/
theorem HasValueAt.pow [Fintype σ] (hsc : IsSphericallyComplete w) {f : MvPowerSeries σ P}
    (hf : HasIntegralCoeffs w f) {z : σ → P} (hz : InOpenUnitPolydisc w z) {y : P}
    (h : HasValueAt w z f y) (n : ℕ) : HasValueAt w z (f ^ n) (y ^ n) := by
  simpa using HasValueAt.prod hsc (Finset.range n) (fun _ _ => hf) hz fun _ _ => h

/-- The value of the monomial `g^v` in a family `g` with integral coefficients is the monomial
value of the values. -/
theorem HasValueAt.finsuppProd [Fintype σ'] (hsc : IsSphericallyComplete w)
    {g : σ → MvPowerSeries σ' P} (hg : ∀ i, HasIntegralCoeffs w (g i)) {z : σ' → P}
    (hz : InOpenUnitPolydisc w z) {b : σ → P} (hb : ∀ i, HasValueAt w z (g i) (b i))
    (v : σ →₀ ℕ) : HasValueAt w z (v.prod fun i e => g i ^ e) (pointMonomial b v) :=
  HasValueAt.prod hsc _ (fun i _ => (hg i).pow _) hz fun i _ => (hb i).pow hsc (hg i) hz _

/-- **Substitution.** Let `g` be a family of series with integral coefficients and constant terms
`0`, with values `b` at a point `z` of the open unit polydisc. The value of `f(g)` at `z` is the
value of the bounded series `f` at `b`. -/
theorem HasValueAt.subst [Fintype σ] [Fintype σ'] (hsc : IsSphericallyComplete w)
    {g : σ → MvPowerSeries σ' P} (hg : ∀ i, HasIntegralCoeffs w (g i))
    (hg0 : ∀ i, constantCoeff (g i) = 0) {f : MvPowerSeries σ P} (hf : IsUnitBounded w f)
    {z : σ' → P} (hz : InOpenUnitPolydisc w z) {b : σ → P}
    (hb : ∀ i, HasValueAt w z (g i) (b i)) {y : P} (hy : HasValueAt w b f y) :
    HasValueAt w z (MvPowerSeries.subst g f) y := by
  classical
  obtain ⟨C, hC⟩ := hf.exists_le
  obtain ⟨r, hr, hzr⟩ := hz.exists_le
  let h : (σ →₀ ℕ) × (σ' →₀ ℕ) → P := fun x =>
    coeff x.1 f * (coeff x.2 (x.1.prod fun i e => g i ^ e) * pointMonomial z x.2)
  have hh : TendsToZero w h := by
    refine tendsToZero_of_le_pow (fun x => max x.1.degree x.2.degree) (fun N => ?_) hr
      (C := C) fun x => ?_
    · exact ((Finsupp.finite_of_degree_le N).prod (Finsupp.finite_of_degree_le N)).subset
        fun x hx => ⟨le_trans (le_max_left x.1.degree x.2.degree) hx,
          le_trans (le_max_right x.1.degree x.2.degree) hx⟩
    · show w (coeff x.1 f * (coeff x.2 (x.1.prod fun i e => g i ^ e) *
        pointMonomial z x.2)) ≤ _
      by_cases hx : x.2.degree < x.1.degree
      · rw [coeff_finsuppProd_eq_zero hg0 _ _ hx, zero_mul, mul_zero, map_zero]
        exact zero_le
      · rw [max_eq_right (not_lt.1 hx), map_mul, map_mul]
        calc w (coeff x.1 f) * (w (coeff x.2 (x.1.prod fun i e => g i ^ e)) *
              w (pointMonomial z x.2)) ≤ C * (1 * r ^ x.2.degree) :=
              mul_le_mul (hC _) (mul_le_mul (HasIntegralCoeffs.finsuppProd hg _ _)
                (valuation_pointMonomial_le hzr _) zero_le zero_le_one) zero_le zero_le
          _ = C * r ^ x.2.degree := by rw [one_mul]
  obtain ⟨Y, hY⟩ := hh.exists_hasValuedSum hsc
  have h1 : HasValuedSum w (fun v => coeff v f * pointMonomial b v) Y :=
    hY.prod_fst hh fun v =>
      (hasValueAt_iff_hasValuedSum.1 (HasValueAt.finsuppProd hsc hg hz hb v)).mul_left _
  have hYe : Y = y := h1.unique hy
  subst hYe
  refine hasValueAt_iff_hasValuedSum.2 (hY.prod_snd hh fun u => ?_)
  set F := (Finsupp.finite_of_degree_le (σ := σ) u.degree).toFinset
  have hF : ∀ v, v ∉ F → u.degree < v.degree := fun v hv => by
    simpa [F] using hv
  have hfin : ∀ v ∉ F, h (v, u) = 0 := fun v hv => by
    show coeff v f * (coeff u (v.prod fun i e => g i ^ e) * pointMonomial z u) = 0
    rw [coeff_finsuppProd_eq_zero hg0 _ _ (hF v hv), zero_mul, mul_zero]
  convert hasValuedSum_of_support_subset (w := w) F hfin using 1
  rw [coeff_subst (hasSubst_of_constantCoeff_zero hg0), finsum_eq_sum_of_support_subset _ ?_,
    Finset.sum_mul]
  · refine Finset.sum_congr rfl fun v _ => ?_
    show coeff v f • coeff u (v.prod fun i e => g i ^ e) * pointMonomial z u =
      coeff v f * (coeff u (v.prod fun i e => g i ^ e) * pointMonomial z u)
    rw [smul_eq_mul, mul_assoc]
  · intro v hv
    by_contra hvF
    apply hv
    show coeff v f • coeff u (v.prod fun i e => g i ^ e) = 0
    rw [coeff_finsuppProd_eq_zero hg0 _ _ (hF v hvF), smul_zero]

end Value

section ValueRingHom

variable {R P σ : Type*} [CommRing R] [Field P] {w : Valuation P ℝ≥0}

/-- A value at a point of the polydisc of radius `r ≤ 1` of a series with coefficients bounded by
`B` is within `B r` of the constant term. -/
theorem HasValueAt.valuation_sub_constantCoeff_le {f : MvPowerSeries σ P} {B r : ℝ≥0}
    (hf : ∀ u, w (coeff u f) ≤ B) (hr : r ≤ 1) {z : σ → P} (hz : ∀ i, w (z i) ≤ r) {y : P}
    (h : HasValueAt w z f y) : w (y - constantCoeff f) ≤ B * r := by
  classical
  have h' : HasValuedSum w (fun u => coeff u (f + C (-constantCoeff f)) * pointMonomial z u)
      (y - constantCoeff f) := by
    rw [sub_eq_add_neg]
    exact ((hasValueAt_iff_hasValuedSum.1 h).add
      (hasValueAt_iff_hasValuedSum.1 (hasValueAt_C z (-constantCoeff f)))).congr
        fun u => by rw [map_add, add_mul]
  refine h'.valuation_le fun u => ?_
  by_cases hu : u = 0
  · subst hu
    simp [coeff_zero_eq_constantCoeff_apply]
  simp only [map_add, coeff_C, hu, ↓reduceIte, add_zero, map_mul]
  have hdeg : 1 ≤ u.degree := by
    by_contra h0
    exact hu ((Finsupp.degree_eq_zero_iff u).1 (by omega))
  calc w (coeff u f) * w (pointMonomial z u) ≤ B * r ^ u.degree :=
        mul_le_mul (hf u) (valuation_pointMonomial_le hz u) zero_le zero_le
    _ ≤ B * r :=
        mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_of_le_one zero_le hr hdeg) zero_le

variable [Fintype σ]

/-- The values `valueAt w z (T b)` at a point `z` of the open unit polydisc of a spherically
complete field, after a ring map `T` into bounded series, form a ring map. -/
def valueRingHom (hsc : IsSphericallyComplete w) (T : R →+* MvPowerSeries σ P)
    (hT : ∀ b, IsUnitBounded w (T b)) {z : σ → P} (hz : InOpenUnitPolydisc w z) : R →+* P where
  toFun b := valueAt w z (T b)
  map_one' := by
    show valueAt w z (T 1) = 1
    rw [map_one]
    simpa using valueAt_C (w := w) z (1 : P)
  map_mul' a b := by
    show valueAt w z (T (a * b)) = valueAt w z (T a) * valueAt w z (T b)
    obtain ⟨y, hy⟩ := exists_hasValueAt hsc (hT a) hz
    obtain ⟨y', hy'⟩ := exists_hasValueAt hsc (hT b) hz
    rw [map_mul, (HasValueAt.mul hsc (hT a) (hT b) hz hy hy').valueAt_eq, hy.valueAt_eq,
      hy'.valueAt_eq]
  map_zero' := by
    show valueAt w z (T 0) = 0
    rw [map_zero]
    simpa using valueAt_C (w := w) z (0 : P)
  map_add' a b := by
    show valueAt w z (T (a + b)) = valueAt w z (T a) + valueAt w z (T b)
    obtain ⟨y, hy⟩ := exists_hasValueAt hsc (hT a) hz
    obtain ⟨y', hy'⟩ := exists_hasValueAt hsc (hT b) hz
    have hs : HasValueAt w z (T (a + b)) (y + y') :=
      hasValueAt_iff_hasValuedSum.2 (((hasValueAt_iff_hasValuedSum.1 hy).add
        (hasValueAt_iff_hasValuedSum.1 hy')).congr fun u => by rw [map_add, map_add, add_mul])
    rw [hs.valueAt_eq, hy.valueAt_eq, hy'.valueAt_eq]

theorem valueRingHom_apply (hsc : IsSphericallyComplete w) (T : R →+* MvPowerSeries σ P)
    (hT : ∀ b, IsUnitBounded w (T b)) {z : σ → P} (hz : InOpenUnitPolydisc w z) (b : R) :
    valueRingHom hsc T hT hz b = valueAt w z (T b) :=
  rfl

/-- `valueRingHom` gives the values of the series. -/
theorem hasValueAt_valueRingHom (hsc : IsSphericallyComplete w) (T : R →+* MvPowerSeries σ P)
    (hT : ∀ b, IsUnitBounded w (T b)) {z : σ → P} (hz : InOpenUnitPolydisc w z) (b : R) :
    HasValueAt w z (T b) (valueRingHom hsc T hT hz b) := by
  obtain ⟨y, hy⟩ := exists_hasValueAt hsc (hT b) hz
  rw [valueRingHom_apply, hy.valueAt_eq]
  exact hy

end ValueRingHom

section Comp

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0} {j : ℕ}

/-- **Composition.** Let `δ` be a family of `j` series in `j` variables with integral coefficients
and constant terms in the open unit disc, with values `b` at a point `a` of the open unit polydisc.
The value of the composition `f ∘ δ` at `a` is the value of the bounded series `f` at `b`. -/
theorem HasValueAt.comp (hsc : IsSphericallyComplete w) {δ : Fin j → MvPowerSeries (Fin j) P}
    (hδ : ∀ m, HasIntegralCoeffs w (δ m)) (hδ0 : ∀ m, w (constantCoeff (δ m)) < 1)
    {f : MvPowerSeries (Fin j) P} (hf : IsUnitBounded w f) {a : Fin j → P}
    (ha : InOpenUnitPolydisc w a) {b : Fin j → P} (hb : ∀ m, HasValueAt w a (δ m) (b m)) {y : P}
    (hy : HasValueAt w b f y) : HasValueAt w a (comp w δ f) y := by
  classical
  obtain ⟨C, hC⟩ := hf.exists_le
  obtain ⟨r, hr, har⟩ := ha.exists_le
  obtain ⟨c, hc, hδc⟩ : ∃ c : ℝ≥0, c < 1 ∧ ∀ m, w (constantCoeff (δ m)) ≤ c :=
    InOpenUnitPolydisc.exists_le (w := w) (z := fun m => constantCoeff (δ m)) hδ0
  -- the weight `s` with `0 < s < 1` and `r, c ≤ s^2`
  set ρ : ℝ≥0 := max (max r c) (1 / 2)
  have hρ : ρ < 1 := max_lt (max_lt hr hc) (by norm_num)
  set s : ℝ≥0 := NNReal.sqrt ρ
  have hs1 : s < 1 := by
    rw [show (1 : ℝ≥0) = NNReal.sqrt 1 by simp]
    exact NNReal.sqrt_lt_sqrt.2 hρ
  have hs0 : 0 < s := NNReal.sqrt_pos.2 (lt_of_lt_of_le (by norm_num) (le_max_right _ _))
  have hss : s ^ 2 = ρ := NNReal.sq_sqrt ρ
  have hrs : ∀ m, w (a m) ≤ s ^ 2 := fun m =>
    (har m).trans (hss ▸ le_max_of_le_left (le_max_left _ _))
  have hcs : ∀ m, w (constantCoeff (δ m)) ≤ s := fun m =>
    (hδc m).trans <| (le_max_right r c).trans <| (le_max_left _ (1 / 2)).trans <|
      (hss ▸ le_rfl : ρ ≤ s ^ 2).trans (pow_le_of_le_one zero_le hs1.le two_ne_zero)
  have hδs : ∀ m u, w (coeff u (δ m)) * s ^ u.degree ≤ s := fun m =>
    valuation_coeff_mul_pow_le_of_integral hs1.le (hδ m) (hcs m)
  have hmon : ∀ (v u : Fin j →₀ ℕ),
      w (coeff u (v.prod fun i e => δ i ^ e)) * s ^ u.degree ≤ s ^ v.degree :=
    valuation_coeff_finsuppProd_mul_pow_le hδs
  have hpt : ∀ u, w (pointMonomial a u) ≤ s ^ u.degree * s ^ u.degree := fun u => by
    rw [← mul_pow, ← sq]
    refine (valuation_pointMonomial_le hrs u).trans ?_
    rw [← pow_mul]
  let h : (Fin j →₀ ℕ) × (Fin j →₀ ℕ) → P := fun x =>
    coeff x.1 f * (coeff x.2 (x.1.prod fun i e => δ i ^ e) * pointMonomial a x.2)
  have hh : TendsToZero w h := by
    refine tendsToZero_of_le_pow (fun x => max x.1.degree x.2.degree) (fun N => ?_) hs1
      (C := C) fun x => ?_
    · exact ((Finsupp.finite_of_degree_le N).prod (Finsupp.finite_of_degree_le N)).subset
        fun x hx => ⟨le_trans (le_max_left x.1.degree x.2.degree) hx,
          le_trans (le_max_right x.1.degree x.2.degree) hx⟩
    · show w (coeff x.1 f * (coeff x.2 (x.1.prod fun i e => δ i ^ e) *
        pointMonomial a x.2)) ≤ _
      rw [map_mul, map_mul]
      calc w (coeff x.1 f) * (w (coeff x.2 (x.1.prod fun i e => δ i ^ e)) *
            w (pointMonomial a x.2))
          ≤ C * (w (coeff x.2 (x.1.prod fun i e => δ i ^ e)) *
            (s ^ x.2.degree * s ^ x.2.degree)) :=
            mul_le_mul (hC _) (mul_le_mul_of_nonneg_left (hpt _) zero_le) zero_le zero_le
        _ = C * ((w (coeff x.2 (x.1.prod fun i e => δ i ^ e)) * s ^ x.2.degree) *
            s ^ x.2.degree) := by ring
        _ ≤ C * (s ^ x.1.degree * s ^ x.2.degree) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hmon _ _) zero_le) zero_le
        _ ≤ C * s ^ max x.1.degree x.2.degree := by
            refine mul_le_mul_of_nonneg_left ?_ zero_le
            rw [← pow_add]
            exact pow_le_pow_of_le_one zero_le hs1.le (max_le (Nat.le_add_right _ _)
              (Nat.le_add_left _ _))
  obtain ⟨Y, hY⟩ := hh.exists_hasValuedSum hsc
  have h1 : HasValuedSum w (fun v => coeff v f * pointMonomial b v) Y :=
    hY.prod_fst hh fun v =>
      (hasValueAt_iff_hasValuedSum.1 (HasValueAt.finsuppProd hsc hδ ha hb v)).mul_left _
  have hYe : Y = y := h1.unique hy
  subst hYe
  refine hasValueAt_iff_hasValuedSum.2 (hY.prod_snd hh fun u => ?_)
  -- the coefficient of `X^u` in the composition is a sum
  have hu : TendsToZero w fun v => coeff v f * coeff u (v.prod fun i e => δ i ^ e) := by
    refine tendsToZero_of_le_pow (fun v => v.degree) Finsupp.finite_of_degree_le hs1
      (C := C / s ^ u.degree) fun v => ?_
    rw [map_mul, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hs0 _), mul_assoc]
    exact mul_le_mul (hC _) (hmon v u) zero_le zero_le
  obtain ⟨z, hz⟩ := hu.exists_hasValuedSum hsc
  have hcoeff : coeff u (Polydisc.comp w δ f) = z := by
    change valuedSum w _ = z
    exact hz.valuedSum_eq
  rw [hcoeff]
  exact (hz.mul_right (pointMonomial a u)).congr fun v => mul_assoc _ _ _

/-- The values at a point of the open unit polydisc of a family with integral coefficients and
constant terms in the open unit disc form a point of the open unit polydisc. -/
theorem inOpenUnitPolydisc_valueAt {σ σ' : Type*} [Fintype σ'] (hsc : IsSphericallyComplete w)
    {δ : σ → MvPowerSeries σ' P} (hδ : ∀ m, HasIntegralCoeffs w (δ m))
    (hδ0 : ∀ m, w (constantCoeff (δ m)) < 1) {a : σ' → P} (ha : InOpenUnitPolydisc w a) :
    InOpenUnitPolydisc w fun m => valueAt w a (δ m) := fun m => by
  show w (valueAt w a (δ m)) < 1
  obtain ⟨y, hy⟩ := exists_hasValueAt hsc (hδ m).isUnitBounded ha
  obtain ⟨r, hr, har⟩ := ha.exists_le
  rw [hy.valueAt_eq]
  refine lt_of_le_of_lt ((hasValueAt_iff_hasValuedSum.1 hy).valuation_le
    (C := max (w (constantCoeff (δ m))) r) fun u => ?_) (max_lt (hδ0 m) hr)
  rcases eq_or_ne u 0 with rfl | hu
  · simp [pointMonomial]
  · rw [map_mul]
    have hd : 1 ≤ u.degree :=
      Nat.one_le_iff_ne_zero.2 fun h => hu ((Finsupp.degree_eq_zero_iff u).1 h)
    calc w (coeff u (δ m)) * w (pointMonomial a u) ≤ 1 * r ^ 1 :=
          mul_le_mul (hδ m u) ((valuation_pointMonomial_le har u).trans
            (pow_le_pow_of_le_one zero_le hr.le hd)) zero_le zero_le_one
      _ ≤ _ := by rw [one_mul, pow_one]; exact le_max_right _ _

/-- **Value of a composition.** For a family `δ` with integral coefficients and constant terms in
the open unit disc, a bounded series `f` and a point `a` of the open unit polydisc, the value of
`f ∘ δ` at `a` is the value of `f` at the point `δ(a)`. -/
theorem valueAt_comp (hsc : IsSphericallyComplete w) {δ : Fin j → MvPowerSeries (Fin j) P}
    (hδ : ∀ m, HasIntegralCoeffs w (δ m)) (hδ0 : ∀ m, w (constantCoeff (δ m)) < 1)
    {f : MvPowerSeries (Fin j) P} (hf : IsUnitBounded w f) {a : Fin j → P}
    (ha : InOpenUnitPolydisc w a) :
    valueAt w a (comp w δ f) = valueAt w (fun m => valueAt w a (δ m)) f := by
  have hb : ∀ m, HasValueAt w a (δ m) (valueAt w a (δ m)) := fun m => by
    obtain ⟨y, hy⟩ := exists_hasValueAt hsc (hδ m).isUnitBounded ha
    rwa [hy.valueAt_eq]
  obtain ⟨y, hy⟩ := exists_hasValueAt hsc hf (inOpenUnitPolydisc_valueAt hsc hδ hδ0 ha)
  rw [hy.valueAt_eq, (HasValueAt.comp hsc hδ hδ0 hf ha hb hy).valueAt_eq]

end Comp

section Map

variable {P Q σ : Type*} [Field P] [Field Q] {w : Valuation P ℝ≥0} {w' : Valuation Q ℝ≥0}

/-- **Values and embeddings.** An isometric embedding `φ` maps a value of `f` at `z` to a value of
the image of `f` at the image of `z`. -/
theorem HasValueAt.map (φ : P →+* Q) (hφ : ∀ x, w' (φ x) = w x) {z : σ → P}
    {f : MvPowerSeries σ P} {y : P} (h : HasValueAt w z f y) :
    HasValueAt w' (fun i => φ (z i)) (MvPowerSeries.map φ f) (φ y) := by
  intro ε hε
  obtain ⟨S, hS⟩ := h ε hε
  refine ⟨S, fun T hT => ?_⟩
  have e : φ y - ∑ u ∈ T, coeff u (MvPowerSeries.map φ f) * u.prod (fun i e => φ (z i) ^ e) =
      φ (y - ∑ u ∈ T, coeff u f * u.prod fun i e => z i ^ e) := by
    simp only [map_sub, map_sum, map_mul, coeff_map, Finsupp.prod, map_prod, map_pow]
  rw [e, hφ]
  exact hS T hT

/-- An isometric embedding keeps the absolute values of the coefficients. -/
theorem valuation_coeff_map (φ : P →+* Q) (hφ : ∀ x, w' (φ x) = w x) (f : MvPowerSeries σ P)
    (u : σ →₀ ℕ) : w' (coeff u (MvPowerSeries.map φ f)) = w (coeff u f) := by
  rw [coeff_map, hφ]

/-- An isometric embedding keeps bounded series bounded. -/
theorem IsUnitBounded.map_of_isometry (φ : P →+* Q) (hφ : ∀ x, w' (φ x) = w x)
    {f : MvPowerSeries σ P} (hf : IsUnitBounded w f) :
    IsUnitBounded w' (MvPowerSeries.map φ f) := by
  obtain ⟨C, hC⟩ := hf.exists_le
  exact isUnitBounded_of_le fun u => by rw [valuation_coeff_map φ hφ]; exact hC u

/-- An isometric embedding keeps integral coefficients integral. -/
theorem HasIntegralCoeffs.map_of_isometry (φ : P →+* Q) (hφ : ∀ x, w' (φ x) = w x)
    {f : MvPowerSeries σ P} (hf : HasIntegralCoeffs w f) :
    HasIntegralCoeffs w' (MvPowerSeries.map φ f) := fun u => by
  rw [valuation_coeff_map φ hφ]
  exact hf u

/-- An isometric embedding keeps sup norms. -/
theorem unitNorm_map (φ : P →+* Q) (hφ : ∀ x, w' (φ x) = w x) (f : MvPowerSeries σ P) :
    unitNorm w' (MvPowerSeries.map φ f) = unitNorm w f := by
  simp only [unitNorm, gaussNorm_eq_iSup_gaussTerm, gaussTerm_one, valuation_coeff_map φ hφ]

end Map

end Polydisc

end Singularity
