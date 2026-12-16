/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.GroupTheory.PGroup
import Singularity.Flows.Proof.Level.DeckGroup
import Singularity.Flows.Proof.Level.OrderPNilpotent

/-!
# Deck transformations have `p`-power order

This file is cut c3 of the input F31 (`Singularity.Model.FlowOfInfiniteDecks`) of the plan for
Statement F (issue #1434). Over a spherically complete field of characteristic `p`, the group of
deck transformations of a model with the deck properties is a `p`-group
(`Singularity.Model.PowerSeriesModel.DeckProperties.isPGroup`).

## Main results

* `Singularity.exists_central_orderP`: modulo a proper normal subgroup of a finite `p`-group
  there is a central element of order `p`.
* `Singularity.Polydisc.valuation_coeff_comp_sub_le`: if `δ` is integral and moves the variables by
  coefficients of absolute value at most `c`, then `f ∘ δ - f` has coefficients at most `B c` when
  those of `f` are at most `B`.
* `Singularity.Polydisc.valuation_coeff_comp_iterate_sub_le`: in characteristic `p`, the `p^e`-th
  iterate of composition with `δ` moves `f` by coefficients at most `B c^(p^e)`.
* `Singularity.Model.PowerSeriesModel.DeckProperties.displacementNorm_pow_le`: the displacement of
  `δ^(p^e)` is at most the `p^e`-th power of the displacement of `δ`.
* `Singularity.Model.PowerSeriesModel.DeckProperties.isPGroup`: the deck group is a `p`-group.

## Proof

Let `T` be composition with `δ`, a linear endomorphism of the bounded series. The coefficient of
`f ∘ δ - f` at `u` is the sum of the terms `a_v (δ^v - X^v)_u`, and the monomials `δ^v` and `X^v`
differ by coefficients at most `c`, so `T - 1` multiplies coefficient bounds by `c`. In
characteristic `p`, `(T - 1)^(p^e) = T^(p^e) - 1`, and `T^(p^e)` is composition with `δ^(p^e)`.
Applied to the variables, this bounds the displacement of `δ^(p^e)` by `r^(p^e)`, where `r < 1` is
the displacement of `δ`. The deck transformations with displacement at most `r` are finitely many,
so their positive displacements are at least some `ε > 0`. For `r^(p^e) < ε` the displacement of
`δ^(p^e)` is `0`, so `δ^(p^e)` is the identity.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

universe u

noncomputable section

namespace Singularity

/-- **A central element of order `p` modulo a proper normal subgroup.** In a finite `p`-group `Γ`
with a proper normal subgroup `H` there is an element `c ∉ H` with `c ^ p ∈ H` whose commutators
with all of `Γ` lie in `H`. -/
theorem exists_central_orderP {Γ : Type*} [Group Γ] [Finite Γ] {p : ℕ} [Fact p.Prime]
    (hΓ : IsPGroup p Γ) (H : Subgroup Γ) [H.Normal] (hH : H ≠ ⊤) :
    ∃ c : Γ, c ∉ H ∧ c ^ p ∈ H ∧ ∀ g, c * g * c⁻¹ * g⁻¹ ∈ H := by
  have hQ : IsPGroup p (Γ ⧸ H) := hΓ.to_quotient H
  obtain ⟨x, hx⟩ : ∃ x, x ∉ H := by
    by_contra h
    exact hH (eq_top_iff.2 fun x _ => not_not.1 fun hx => h ⟨x, hx⟩)
  have : Nontrivial (Γ ⧸ H) :=
    ⟨⟨(x : Γ ⧸ H), 1, fun e => hx ((QuotientGroup.eq_one_iff x).1 e)⟩⟩
  have := hQ.center_nontrivial
  have hdvd : p ∣ Nat.card (Subgroup.center (Γ ⧸ H)) :=
    (hQ.to_subgroup _).card_eq_or_dvd.resolve_left Finite.one_lt_card.ne'
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' p hdvd
  obtain ⟨c, hc⟩ := QuotientGroup.mk_surjective (z : Γ ⧸ H)
  have hz' : ∀ g : Γ ⧸ H, g * z = z * g := Subgroup.mem_center_iff.1 z.2
  refine ⟨c, fun h => ?_, ?_, fun g => ?_⟩
  · have e : z = 1 := Subtype.ext (hc ▸ (QuotientGroup.eq_one_iff c).2 h)
    rw [e, orderOf_one] at hz
    exact (Fact.out : p.Prime).one_lt.ne hz
  · rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, hc, ← Subgroup.coe_pow, ← hz,
      pow_orderOf_eq_one, Subgroup.coe_one]
  · rw [← QuotientGroup.eq_one_iff]
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hc]
    rw [← hz', mul_inv_cancel_right, mul_inv_cancel]

namespace Polydisc

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0} {j : ℕ} {δ : Fin j → MvPowerSeries (Fin j) P}

/-- An integral family with displacement at most `c` moves the variables by coefficients of
absolute value at most `c`. -/
theorem valuation_coeff_sub_X_le_of_displacementNorm_le (hδ : ∀ m, HasIntegralCoeffs w (δ m))
    {c : ℝ≥0} (hdisp : displacementNorm w δ ≤ c) (m : Fin j) (u : Fin j →₀ ℕ) :
    w (coeff u (δ m - X m)) ≤ c := by
  have hb : IsUnitBounded w (δ m - X m) := isUnitBounded_of_le (C := 1) fun u => by
    rw [map_sub]
    exact (w.map_sub _ _).trans (max_le (hδ m u) (hasIntegralCoeffs_X w m u))
  have h := (hb.valuation_coeff_le u).trans ((le_ciSup
    (Set.finite_range fun m => unitNorm w (δ m - X m)).bddAbove m).trans hdisp)
  exact_mod_cast h

/-- **The displacement bound.** If the integral family `δ` moves the variables by coefficients at
most `c`, then `f ∘ δ - f` has coefficients at most `B c` when those of `f` are at most `B`. -/
theorem valuation_coeff_comp_sub_le (hsc : IsSphericallyComplete w)
    (hδ : ∀ m, HasIntegralCoeffs w (δ m)) (hδ0 : ∀ m, w (constantCoeff (δ m)) < 1) {c B : ℝ≥0}
    (hc : ∀ m u, w (coeff u (δ m - X m)) ≤ c) {f : MvPowerSeries (Fin j) P}
    (hf : ∀ v, w (coeff v f) ≤ B) (u : Fin j →₀ ℕ) : w (coeff u (comp w δ f - f)) ≤ B * c := by
  have hfb : IsUnitBounded w f := isUnitBounded_of_le hf
  have hX0 : ∀ m, w (constantCoeff (X m : MvPowerSeries (Fin j) P)) < 1 := fun m => by
    simp [constantCoeff_X]
  have hX := hasValuedSum_coeff_comp hsc (fun m => hasIntegralCoeffs_X w m) hX0 hfb u
  rw [comp_X] at hX
  rw [map_sub]
  refine ((hasValuedSum_coeff_comp hsc hδ hδ0 hfb u).sub hX).valuation_le fun v => ?_
  rw [← mul_sub, ← map_sub, map_mul]
  simpa using mul_le_mul (hf v) (valuation_coeff_finsuppProd_sub_le hδ
    (fun m => hasIntegralCoeffs_X w m) hc v u) zero_le zero_le

/-- **Iterates in characteristic `p`.** If the integral family `δ` moves the variables by
coefficients at most `c`, the `p^e`-th iterate of composition with `δ` moves `f` by coefficients at
most `B c^(p^e)` when those of `f` are at most `B`. -/
theorem valuation_coeff_comp_iterate_sub_le {p : ℕ} [Fact p.Prime] [CharP P p]
    (hsc : IsSphericallyComplete w) (hδ : ∀ m, HasIntegralCoeffs w (δ m))
    (hδ0 : ∀ m, w (constantCoeff (δ m)) < 1) {c B : ℝ≥0}
    (hc : ∀ m u, w (coeff u (δ m - X m)) ≤ c) {f : MvPowerSeries (Fin j) P}
    (hf : ∀ v, w (coeff v f) ≤ B) (e : ℕ) (u : Fin j →₀ ℕ) :
    w (coeff u ((comp w δ)^[p ^ e] f - f)) ≤ B * c ^ p ^ e := by
  set T := compLin w hsc hδ hδ0
  have hT : ∀ (k : ℕ) (g : boundedSubmodule w j),
      ((T ^ k) g : MvPowerSeries (Fin j) P) = (comp w δ)^[k] g := fun k g => by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', Module.End.mul_apply, Function.iterate_succ_apply', ← ih]; rfl
  have hsub : (T - 1) ^ p ^ e = T ^ p ^ e - 1 := by
    have h := congrArg (Polynomial.aeval T)
      (sub_pow_char_pow (p := p) (x := (Polynomial.X : Polynomial P)) (y := 1) (n := e))
    simpa using h
  have hD : ∀ (k : ℕ) (g : boundedSubmodule w j) (B : ℝ≥0),
      (∀ v, w (coeff v (g : MvPowerSeries (Fin j) P)) ≤ B) →
      ∀ u, w (coeff u (((T - 1) ^ k) g : MvPowerSeries (Fin j) P)) ≤ B * c ^ k := by
    intro k
    induction k with
    | zero => intro g B hg u; simpa using hg u
    | succ k ih =>
      intro g B hg u
      rw [pow_succ, Module.End.mul_apply, pow_succ, mul_comm (c ^ k) c, ← mul_assoc]
      exact ih _ _ (fun v => valuation_coeff_comp_sub_le hsc hδ hδ0 hc hg v) u
  have h := hD (p ^ e) ⟨f, isUnitBounded_of_le hf⟩ B hf u
  rwa [hsub, LinearMap.sub_apply, Module.End.one_apply, Submodule.coe_sub, hT] at h

/-- The iterates of composition of families, applied to the identity family, are the iterates of
composition applied to the variables. -/
theorem compFamily_iterate_apply (δ : Fin j → MvPowerSeries (Fin j) P) (k : ℕ) (m : Fin j) :
    ((compFamily w δ)^[k] fun i => X i) m = (comp w δ)^[k] (X m) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]; rfl

/-- The displacement is nonnegative. -/
theorem displacementNorm_nonneg (δ : Fin j → MvPowerSeries (Fin j) P) :
    0 ≤ displacementNorm w δ :=
  Real.iSup_nonneg fun _ => unitNorm_nonneg _

end Polydisc

namespace Model

open Polydisc

namespace PowerSeriesModel

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K}
  {S : PowerSeriesModel p w η t j} {hj : j ≤ n}

/-- A deck transformation with displacement `0` is the identity family. -/
theorem IsDeckTransformation.eq_X_of_displacementNorm_eq_zero
    {δ : Fin j → MvPowerSeries (Fin j) P} (hδ : S.IsDeckTransformation hj δ)
    (h : displacementNorm w δ = 0) : δ = fun m => X m := by
  funext m
  rw [← sub_eq_zero]
  ext u
  have h0 := valuation_coeff_sub_X_le_of_displacementNorm_le (c := 0) hδ.1.1
    (by rw [h, NNReal.coe_zero]) m u
  rw [map_zero]
  exact (Valuation.zero_iff w).1 (le_antisymm h0 zero_le)

variable (hD : S.DeckProperties hj) (hsc : IsSphericallyComplete w)
include hD hsc

/-- The powers of a deck transformation in the deck group are the iterates of composition. -/
theorem DeckProperties.group_pow_val (a : S.DeckTransformations hj) (n : ℕ) :
    letI := hD.group hsc
    (a ^ n).1 = (Polydisc.compFamily w a.1)^[n] fun m => X m := by
  let _ := hD.group hsc
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih => rw [pow_succ, Function.iterate_succ_apply', ← ih]; rfl

/-- **Contraction of the displacement.** In characteristic `p`, the displacement of `δ^(p^e)` is at
most the `p^e`-th power of the displacement of `δ`. -/
theorem DeckProperties.displacementNorm_pow_le [Fact p.Prime] [CharP P p]
    (a : S.DeckTransformations hj) (e : ℕ) :
    letI := hD.group hsc
    displacementNorm w (a ^ p ^ e).1 ≤ displacementNorm w a.1 ^ p ^ e := by
  let _ := hD.group hsc
  set c : ℝ≥0 := ⟨displacementNorm w a.1, displacementNorm_nonneg _⟩
  have hc := valuation_coeff_sub_X_le_of_displacementNorm_le (c := c) a.2.1.1 le_rfl
  rw [hD.group_pow_val hsc]
  refine Real.iSup_le (fun m => ?_) (pow_nonneg (displacementNorm_nonneg _) _)
  rw [compFamily_iterate_apply]
  refine unitNorm_le_of_forall (pow_nonneg (displacementNorm_nonneg _) _) fun u => ?_
  have h := valuation_coeff_comp_iterate_sub_le hsc a.2.1.1 a.2.1.2.1 hc (B := 1)
    (hasIntegralCoeffs_X w m) e u
  rw [one_mul] at h
  exact_mod_cast h

/-- **Deck transformations have `p`-power order.** Over a spherically complete field of
characteristic `p`, the deck transformations of a model with the deck properties form a `p`-group.
The characteristic `p` is a hypothesis here; for the input F31 it follows from `CharP K p`, the
exponential characteristic `p` of `P` and the injectivity of `η`. -/
theorem DeckProperties.isPGroup [Fact p.Prime] [CharP P p] :
    letI := hD.group hsc
    IsPGroup p (S.DeckTransformations hj) := by
  let _ := hD.group hsc
  intro a
  set r := displacementNorm w a.1
  have hr0 : 0 ≤ r := displacementNorm_nonneg _
  have hr1 : r < 1 := hD.displacementNorm_lt a.1 a.2
  have hp := (Fact.out : p.Prime)
  -- the positive displacements at most `r` are at least `ε > 0`
  set T : Finset ℝ := insert 1
    (((hD.finite r hr1).image (displacementNorm w)).toFinset.filter (0 < ·))
  have hT : T.Nonempty := Finset.insert_nonempty _ _
  have hε0 : 0 < T.min' hT := by
    rcases Finset.mem_insert.1 (T.min'_mem hT) with h | h
    · rw [h]
      exact one_pos
    · exact (Finset.mem_filter.1 h).2
  have hε : ∀ δ, S.IsDeckTransformation hj δ → displacementNorm w δ ≤ r →
      0 < displacementNorm w δ → T.min' hT ≤ displacementNorm w δ := fun δ hδ hδr hpos =>
    T.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_filter.2
      ⟨(Set.Finite.mem_toFinset _).2 ⟨δ, ⟨hδ, hδr⟩, rfl⟩, hpos⟩))
  obtain ⟨e, he⟩ := _root_.exists_pow_lt_of_lt_one hε0 hr1
  refine ⟨e, Subtype.ext ?_⟩
  have hb := hD.displacementNorm_pow_le hsc a e
  have hbr : displacementNorm w (a ^ p ^ e).1 ≤ r :=
    hb.trans (pow_le_of_le_one hr0 hr1.le (pow_ne_zero _ hp.ne_zero))
  have hlt : displacementNorm w (a ^ p ^ e).1 < T.min' hT :=
    hb.trans_lt ((pow_le_pow_of_le_one hr0 hr1.le (Nat.lt_pow_self hp.one_lt).le).trans_lt he)
  have h0 : displacementNorm w (a ^ p ^ e).1 = 0 := by
    by_contra hne
    exact (hε _ (a ^ p ^ e).2 hbr
      (lt_of_le_of_ne (displacementNorm_nonneg _) (Ne.symm hne))).not_gt hlt
  exact (a ^ p ^ e).2.eq_X_of_displacementNorm_eq_zero h0

end PowerSeriesModel

end Model

end Singularity
