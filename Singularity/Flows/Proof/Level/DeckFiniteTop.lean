/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.Isometric.DeckBaseChange

/-!
# Finitely many deck transformations at the top level

This file is cut c4 of the input F31 (`Singularity.Model.FlowOfInfiniteDecks`) of the plan for
Statement F (issue #1434). At the level `j = n`, where every variable is a base variable, a model
with the deck properties over a spherically complete field has at most one deck transformation,
the identity, so it has finitely many
(`Singularity.Model.PowerSeriesModel.DeckProperties.deckTransformationsFinite_of_eq`).

## Proof

* Points are separated by the values of the series `Φ(h)`
  (`Singularity.Model.IsVirtualCoordinates.eq_of_forall_valueAt_eq`): each variable `X_m` agrees
  with a combination `∑_s c_s Φ(h_s)` with bounded coefficients on the exponents below `p^N`, so
  two such points differ by at most a constant times `r^(p^N)` for every `N`, where `r < 1`
  bounds them (`Singularity.Polydisc.HasValueAt.valuation_le_of_coeff_eq_zero`).
* At `j = n` there are no fibre variables, so the restriction of a series to the fibre over `a` is
  the constant given by its value at `a` (`Singularity.Model.restrictFibreAt_self`). The fibre norm
  of `Φ(g) - y` at `a` is then the absolute value of `Φ(g)(a) - y`, so two points with the same
  fibre norms give every `Φ(g)` the same value, and they are equal
  (`Singularity.Model.PowerSeriesModel.eq_of_hasSameFibreNorms`).
* A deck transformation `δ` moves the origin to a point with the same fibre norms, so `δ(0) = 0`,
  and by the uniqueness in the deck properties `δ` is the identity.

## Main results

* `Singularity.Polydisc.HasValueAt.valuation_le_of_coeff_eq_zero`: the value bound for series
  vanishing on the exponents below `q`.
* `Singularity.Model.IsVirtualCoordinates.eq_of_forall_valueAt_eq`: virtual coordinates separate
  the points of the open unit polydisc.
* `Singularity.Model.restrictFibreAt_self`: at `j = n` fibre restrictions are constants.
* `Singularity.Model.PowerSeriesModel.eq_of_hasSameFibreNorms`: at `j = n` points with the same
  fibre norms are equal.
* `Singularity.Model.PowerSeriesModel.DeckProperties.deckTransformationsFinite_of_eq`: finitely
  many deck transformations at `j = n`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

universe u

namespace Singularity

namespace Polydisc

variable {P σ : Type*} [Field P] {w : Valuation P ℝ≥0}

/-- **The value bound on high exponents.** Let the coefficients of `f` be bounded by `B` and vanish
at every exponent `u` with `u_i < q` for all `i`. At a point of the polydisc of radius `r ≤ 1`,
the value of `f` has absolute value at most `B r^q`. -/
theorem HasValueAt.valuation_le_of_coeff_eq_zero {f : MvPowerSeries σ P} {B r : ℝ≥0} {q : ℕ}
    (hf : ∀ u, w (coeff u f) ≤ B) (h0 : ∀ u, (∀ i, u i < q) → coeff u f = 0) (hr : r ≤ 1)
    {z : σ → P} (hz : ∀ i, w (z i) ≤ r) {y : P} (h : HasValueAt w z f y) : w y ≤ B * r ^ q := by
  refine (hasValueAt_iff_hasValuedSum.1 h).valuation_le fun u => ?_
  rw [map_mul]
  by_cases hu : ∀ i, u i < q
  · rw [h0 u hu, map_zero, zero_mul]
    exact zero_le
  · push Not at hu
    obtain ⟨i, hi⟩ := hu
    exact mul_le_mul (hf u) ((valuation_pointMonomial_le hz u).trans
      (pow_le_pow_of_le_one zero_le hr (hi.trans (Finsupp.le_degree i u)))) zero_le zero_le

end Polydisc

namespace Model

open Polydisc

section Separation

variable {k F P σ : Type*} [Field k] [Field F] [Field P] [Algebra k F] [Algebra k P] {p : ℕ}
  {w : Valuation P ℝ≥0} [Fintype σ] [DecidableEq σ] {η : F →ₐ[k] P}
  {Φ : F →ₐ[k] MvPowerSeries σ P}

/-- **Separation of points.** Over a spherically complete field, for `p > 1`, two points of the
open unit polydisc at which every series `Φ(h)` of a system of virtual coordinates takes the same
value are equal. -/
theorem IsVirtualCoordinates.eq_of_forall_valueAt_eq (hΦ : IsVirtualCoordinates p w η Φ)
    (hp : 1 < p) (hsc : IsSphericallyComplete w) {a a' : σ → P} (ha : InOpenUnitPolydisc w a)
    (ha' : InOpenUnitPolydisc w a') (h : ∀ g, valueAt w a (Φ g) = valueAt w a' (Φ g)) :
    a = a' := by
  funext m
  by_contra hne
  have hd : 0 < w (a m - a' m) := by
    rw [pos_iff_ne_zero, Ne, Valuation.zero_iff, sub_eq_zero]
    exact hne
  obtain ⟨r₁, hr₁, hz₁⟩ := ha.exists_le
  obtain ⟨r₂, hr₂, hz₂⟩ := ha'.exists_le
  set r := max r₁ r₂
  have hr : r < 1 := max_lt hr₁ hr₂
  have hza : ∀ i, w (a i) ≤ r := fun i => (hz₁ i).trans (le_max_left _ _)
  have hza' : ∀ i, w (a' i) ≤ r := fun i => (hz₂ i).trans (le_max_right _ _)
  obtain ⟨e, he⟩ := _root_.exists_pow_lt_of_lt_one (div_pos hd two_pos) hr
  have he' : 2 * r ^ e < w (a m - a' m) := (lt_div_iff₀' two_pos).1 he
  -- `X_m` is a combination of the `Φ(h)` on the exponents below `p^e`
  obtain ⟨s, g, c, hc, hsum⟩ := hΦ.exists_sum e m 2 one_lt_two
  set f : MvPowerSeries σ P := ∑ i, c i • Φ (g i) - X m with hf_def
  have hf : ∀ u, w (coeff u f) ≤ 2 := fun u => by
    rw [hf_def, map_sub, map_sum]
    refine (w.map_sub _ _).trans (max_le (w.map_sum_le fun i _ => ?_) ?_)
    · rw [coeff_smul, map_mul]
      exact (mul_le_mul_of_nonneg_left (hΦ.valuation_coeff_le (g i) u) zero_le).trans (hc i)
    · rw [coeff_X]
      split_ifs <;> simp
  have h0 : ∀ u, (∀ i, u i < p ^ e) → coeff u f = 0 := fun u hu => by
    rw [hf_def, map_sub, hsum u hu, sub_self]
  have hval : ∀ b : σ → P, InOpenUnitPolydisc w b →
      HasValueAt w b f (∑ i, c i * valueAt w b (Φ (g i)) + -1 * b m) := by
    intro b hb
    have hfeq : f = ∑ i, C (c i) * Φ (g i) + C (-1) * X m := by
      simp [hf_def, smul_eq_C_mul, sub_eq_add_neg]
    rw [hfeq]
    refine (HasValueAt.sum fun i _ => ?_).add ((hasValueAt_X b m).C_mul (-1))
    obtain ⟨y, hy⟩ := exists_hasValueAt hsc (isUnitBounded_of_le (hΦ.valuation_coeff_le (g i))) hb
    rw [hy.valueAt_eq]
    exact hy.C_mul (c i)
  have hle : r ^ p ^ e ≤ r ^ e := pow_le_pow_of_le_one zero_le hr.le (Nat.lt_pow_self hp).le
  have h₁ := (hval a ha).valuation_le_of_coeff_eq_zero hf h0 hr.le hza
  have h₂ := (hval a' ha').valuation_le_of_coeff_eq_zero hf h0 hr.le hza'
  simp_rw [h] at h₁
  have hsub : a m - a' m = (∑ i, c i * valueAt w a' (Φ (g i)) + -1 * a' m) -
      (∑ i, c i * valueAt w a' (Φ (g i)) + -1 * a m) := by ring
  have hlt : w (a m - a' m) ≤ 2 * r ^ p ^ e := by
    rw [hsub]
    exact (w.map_sub _ _).trans (max_le h₂ h₁)
  exact absurd ((hlt.trans (mul_le_mul_of_nonneg_left hle zero_le)).trans_lt he') (lt_irrefl _)

end Separation

section Top

variable {P : Type*} [Field P] (w : Valuation P ℝ≥0) {n : ℕ}

private theorem frameCoeff_zero_self (hj : n ≤ n) (f : MvPowerSeries (Fin n) P) :
    frameCoeff hj f 0 = f := by
  funext J
  simp only [frameCoeff, Finsupp.mapDomain_zero, add_zero, Fin.castLE_rfl, Finsupp.mapDomain_id]
  rfl

/-- At the level `j = n` there are no fibre variables, and the restriction of a series to the fibre
over `a` is the constant given by its value at `a`. -/
theorem restrictFibreAt_self (hj : n ≤ n) (a : Fin n → P) (f : MvPowerSeries (Fin n) P) :
    restrictFibreAt w hj a f = C (valueAt w a f) := by
  have : IsEmpty (FibreIndex n n) := ⟨fun m => absurd m.2 (not_le.2 m.1.2)⟩
  ext I
  obtain rfl : I = 0 := Subsingleton.elim _ _
  rw [coeff_zero_C]
  change valueAt w a (frameCoeff hj f 0) = _
  rw [frameCoeff_zero_self]

end Top

namespace PowerSeriesModel

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K}

/-- **Separation by fibre norms at the top level.** At the level `j = n`, over a spherically
complete field, two points with the same fibre norms are equal. -/
theorem eq_of_hasSameFibreNorms [Fact p.Prime] (S : PowerSeriesModel p w η t j) (hj : j ≤ n)
    (hjn : j = n) (hsc : IsSphericallyComplete w) {a a' : Fin j → P}
    (h : S.HasSameFibreNorms hj a a') : a = a' := by
  subst hjn
  obtain ⟨⟨ha, ha', -⟩, hn⟩ := h
  refine S.isVirtualCoordinates.eq_of_forall_valueAt_eq (Fact.out : p.Prime).one_lt hsc ha ha'
    fun g => ?_
  -- the fibre norm of `Φ(g) - y` at `b` is `|Φ(g)(b) - y|`
  have hnorm : ∀ (b : Fin j → P) (y : P),
      S.fibreNorm hj b ![1, -y] ![g, 1] = w (valueAt w b (S.Φ g) - y) := by
    intro b y
    have h1 : valueAt w b (S.Φ 1) = 1 := by
      simpa using valueAt_C (w := w) b (1 : P)
    have hsum : ∑ s, (![1, -y] : Fin 2 → P) s • restrictFibreAt w hj b (S.Φ (![g, 1] s)) =
        C (valueAt w b (S.Φ g) - y) := by
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        restrictFibreAt_self, h1, smul_eq_C_mul, ← map_mul, ← map_add]
      congr 1
      ring
    rw [fibreNorm, hsum, Hull.unitNorm_C]
  have key := hn 2 ![1, -valueAt w a' (S.Φ g)] ![g, 1]
  rw [hnorm, hnorm, sub_self, map_zero] at key
  exact sub_eq_zero.1 ((Valuation.zero_iff w).1 (by exact_mod_cast key))

variable {S : PowerSeriesModel p w η t j} {hj : j ≤ n}

/-- **Finitely many deck transformations at the top level.** At the level `j = n`, over a
spherically complete field, the only deck transformation of a model with the deck properties is the
identity, so there are finitely many. -/
theorem DeckProperties.deckTransformationsFinite_of_eq [Fact p.Prime]
    (hsc : IsSphericallyComplete w) (hjn : j = n) (hD : S.DeckProperties hj) :
    S.DeckTransformationsFinite hj := by
  have h0 := inOpenUnitPolydisc_zero (w := w) (j := j)
  have key : ∀ δ, S.IsDeckTransformation hj δ → δ = fun m => X m := fun δ hδ =>
    hD.free 0 h0 δ _ hδ (S.isDeckTransformation_X hj)
      ((S.eq_of_hasSameFibreNorms hj hjn hsc (hD.hasSameFibreNorms δ hδ 0 h0)).symm.trans
        (funext fun m => (valueAt_X w _ m).symm))
  exact Set.Subsingleton.finite fun δ hδ δ' hδ' => (key δ hδ).trans (key δ' hδ').symm

end PowerSeriesModel

end Model

end Singularity
