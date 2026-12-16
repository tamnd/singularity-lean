/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.LevelData

/-!
# Homogeneity of polydisc hulls

This file is item F20 of the plan for Statement F (issue #1434). It proves the
properties of a polydisc hull `ex : M → P[[X_0, ..., X_{m-1}]]` of a subfield `M` of `K` over `B₀`
(`Singularity.Hull.PolydiscHull`) that follow from its definition: hulls are homogeneous under
automorphisms trivial on the graded ring, and each hull variable has an orbit with uncountably
many residues. As in `Level/HullDefs.lean`, absolute values are given by real valuations.

* Values. Values of series at a point are additive and linear over constants, a variable `X_l`
  has the value `z_l` at `z`, and every series has its constant term as value at the origin.
* Automorphisms trivial on the graded ring (`Singularity.Hull.IsTrivialOnGraded`) are isometric
  and form a group.
* Points of a hull. Let `z` be a point of the closed unit polydisc of a big extension `Q`. The
  values `y(h) = ex(h)(z)` are the images `g(η(h))` under an automorphism `g` trivial on the graded
  ring, so `|y(h) - η(h)| < |η(h)|` for `h ≠ 0`, and `y(h) = η(h)` for `h ∈ B₀`.
* Homogeneity. For two points `z` and `z'` of the closed unit polydisc, some automorphism trivial on
  the graded ring sends the values at `z` to the values at `z'`, and preserves the sup norm of
  every combination `∑_s c_s ex(h_s)` when it is applied to the coefficients `c_s`.
* Coordinates. Each variable is a combination `X_l = ∑_s c_s ex(h_s)`. Taking `z = ζ e_l` shows
  that `∑_s c_s g(η(h_s))` takes every value `ζ` of the closed unit disc as `g` runs over the
  automorphisms trivial on the graded ring. Over a large field there are uncountably many such `ζ`
  of absolute value `1` with pairwise differences of absolute value `1`, so this orbit has
  uncountably many residues.

* Existence. `Singularity.Model.ExistsHullOfModel` is the existence of hulls for a model with
  fibre coordinates over a large field: after base change to a big isometric extension, its
  subfield has hulls over the base field lying over the restriction of the model to the fibre,
  shrunk to any radius below `1`.
  It is an input of the descent until it is proved. Existence needs hypotheses: with `M = B₀` and `m ≥ 1`, every `ex(h)` is a constant, so
  no variable lies in their span and there is no hull. In no variables the constant expansion is
  a hull (`Singularity.Hull.PolydiscHull.const`), which settles the levels `j ≥ n`.

## Main definitions

* `Singularity.Hull.PolydiscHull.const`: the constant hull in no variables.
* `Singularity.Model.ExistsHullOfModel`: hulls of models with fibre coordinates exist.

## Main results

* `Singularity.Polydisc.HasValueAt.add`, `HasValueAt.C_mul`, `HasValueAt.sum`,
  `Singularity.Polydisc.hasValueAt_X` and `Singularity.Polydisc.hasValueAt_zero`.
* `Singularity.Hull.IsTrivialOnGraded.valuation_eq`, `IsTrivialOnGraded.symm` and
  `IsTrivialOnGraded.trans`.
* `Singularity.IsLargeValuedField.exists_uncountable_pairwise`: a large field has uncountably many
  elements of absolute value `1` with pairwise differences of absolute value `1`.
* `Singularity.Hull.PolydiscHull.unitNorm_ex`: the sup norm of `ex(h)` is `|η(h)|`.
* `Singularity.Hull.PolydiscHull.map_eq_of_mem` and `PolydiscHull.valuation_sub_lt`: the
  automorphism of a point fixes `η(B₀)` and moves `η(h)` by less than `|η(h)|`.
* `Singularity.Hull.PolydiscHull.exists_move`: homogeneity of hulls.
* `Singularity.Hull.PolydiscHull.exists_sum_eq_X` and `PolydiscHull.exists_coord`: the variables
  as combinations of the `ex(h)`, and the orbits of these combinations.
* `Singularity.Hull.PolydiscHull.exists_uncountable_orbit`: each variable has an orbit with
  uncountably many residues.
* `Singularity.Model.exists_hull_of_le` and `Singularity.Model.exists_hull_baseChange_of_le`:
  hulls of models exist at the levels `j ≥ n`.
* `Singularity.Model.PowerSeriesModel.isBaseChange_map`: a model mapped to a big extension is a
  base change.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

universe u

noncomputable section

namespace Singularity

namespace Polydisc

section Value

variable {P σ : Type*} [Field P] {w : Valuation P ℝ≥0}

/-- Values are additive. -/
theorem HasValueAt.add {z : σ → P} {f g : MvPowerSeries σ P} {y y' : P}
    (hf : HasValueAt w z f y) (hg : HasValueAt w z g y') : HasValueAt w z (f + g) (y + y') := by
  classical
  intro ε hε
  obtain ⟨S, hS⟩ := hf ε hε
  obtain ⟨S', hS'⟩ := hg ε hε
  refine ⟨S ∪ S', fun T hT => ?_⟩
  have h1 := hS T (Finset.subset_union_left.trans hT)
  have h2 := hS' T (Finset.subset_union_right.trans hT)
  have : y + y' - ∑ u ∈ T, coeff u (f + g) * u.prod (fun i e => z i ^ e) =
      (y - ∑ u ∈ T, coeff u f * u.prod fun i e => z i ^ e) +
        (y' - ∑ u ∈ T, coeff u g * u.prod fun i e => z i ^ e) := by
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    ring
  rw [this]
  exact (w.map_add _ _).trans_lt (max_lt h1 h2)

/-- Values are linear over constants. -/
theorem HasValueAt.C_mul {z : σ → P} {f : MvPowerSeries σ P} {y : P} (hf : HasValueAt w z f y)
    (c : P) : HasValueAt w z (C c * f) (c * y) := by
  by_cases hc : c = 0
  · subst hc
    simpa using hasValueAt_C (w := w) z (0 : P)
  have hc' : 0 < w c := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hc)
  intro ε hε
  obtain ⟨S, hS⟩ := hf (ε / w c) (div_pos hε hc')
  refine ⟨S, fun T hT => ?_⟩
  have : c * y - ∑ u ∈ T, coeff u (C c * f) * u.prod (fun i e => z i ^ e) =
      c * (y - ∑ u ∈ T, coeff u f * u.prod fun i e => z i ^ e) := by
    simp only [coeff_C_mul, mul_sub, Finset.mul_sum, mul_assoc]
  rw [this, map_mul]
  calc w c * w (y - ∑ u ∈ T, coeff u f * u.prod fun i e => z i ^ e) < w c * (ε / w c) :=
        mul_lt_mul_of_pos_left (hS T hT) hc'
    _ = ε := by rw [mul_div_assoc', mul_div_cancel_left₀ _ hc'.ne']

/-- Values of finite sums. -/
theorem HasValueAt.sum {ι : Type*} {z : σ → P} {t : Finset ι} {f : ι → MvPowerSeries σ P}
    {y : ι → P} (h : ∀ s ∈ t, HasValueAt w z (f s) (y s)) :
    HasValueAt w z (∑ s ∈ t, f s) (∑ s ∈ t, y s) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using hasValueAt_C (w := w) z (0 : P)
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a t)).add
      (ih fun s hs => h s (Finset.mem_insert_of_mem hs))

/-- The variable `X_l` has the value `z_l` at `z`. -/
theorem hasValueAt_X [DecidableEq σ] (z : σ → P) (l : σ) :
    HasValueAt w z (X l : MvPowerSeries σ P) (z l) := by
  intro ε hε
  refine ⟨{Finsupp.single l 1}, fun T hT => ?_⟩
  have hsum : ∑ u ∈ T, coeff u (X l : MvPowerSeries σ P) * (u.prod fun i e => z i ^ e) = z l := by
    rw [Finset.sum_eq_single_of_mem _ (hT (Finset.mem_singleton_self _))]
    · simp [coeff_X, Finsupp.prod_single_index]
    · intro u _ hu
      simp [coeff_X, hu]
  rw [hsum, sub_self, map_zero]
  exact hε

/-- Every series has its constant term as value at the origin. -/
theorem hasValueAt_zero (f : MvPowerSeries σ P) :
    HasValueAt w (0 : σ → P) f (constantCoeff f) := by
  classical
  intro ε hε
  refine ⟨{0}, fun T hT => ?_⟩
  have hsum : ∑ u ∈ T, coeff u f * (u.prod fun i e => (0 : σ → P) i ^ e) = constantCoeff f := by
    rw [Finset.sum_eq_single_of_mem _ (hT (Finset.mem_singleton_self _))]
    · simp [coeff_zero_eq_constantCoeff_apply]
    · intro u _ hu
      obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hu
      rw [Finsupp.prod, Finset.prod_eq_zero (i := i) (Finsupp.mem_support_iff.2 hi), mul_zero]
      exact zero_pow hi
  rw [hsum, sub_self, map_zero]
  exact hε

end Value

end Polydisc

namespace IsLargeValuedField

variable {k P : Type*} [Field k] [Field P] [Algebra k P] {v : Valuation P ℝ≥0}

/-- A large valued field has uncountably many elements of absolute value `1` whose pairwise
differences have absolute value `1`, so they have distinct nonzero residues. -/
theorem exists_uncountable_pairwise (h : IsLargeValuedField k v) :
    ∃ S : Set P, ¬ S.Countable ∧ (∀ x ∈ S, v x = 1) ∧ S.Pairwise fun x y => v (x - y) = 1 := by
  obtain ⟨S, hS, hG⟩ := h.exists_uncountable
  refine ⟨S, hS, fun x hx => ?_, fun x hx y hy hxy => ?_⟩
  · simpa using hG (MvPolynomial.X ⟨x, hx⟩) (MvPolynomial.X_ne_zero _)
  · have hne : (MvPolynomial.X ⟨x, hx⟩ - MvPolynomial.X ⟨y, hy⟩ : MvPolynomial S k) ≠ 0 :=
      sub_ne_zero.2 fun h' => hxy (congrArg Subtype.val (MvPolynomial.X_injective h'))
    simpa using hG _ hne

end IsLargeValuedField

namespace Hull

open Polydisc

section Isometry

variable {k Q : Type*} [Field k] [Field Q] [Algebra k Q] {w : Valuation Q ℝ≥0}

/-- An automorphism trivial on the graded ring is isometric. -/
theorem IsTrivialOnGraded.valuation_eq {g : Q ≃ₐ[k] Q} (hg : IsTrivialOnGraded w g) (a : Q) :
    w (g a) = w a := by
  by_cases ha : a = 0
  · simp [ha]
  have : g a = a + (g a - a) := by ring
  rw [this]
  exact w.map_add_eq_of_lt_left (hg a ha)

/-- The inverse of an automorphism trivial on the graded ring is trivial on the graded ring. -/
theorem IsTrivialOnGraded.symm {g : Q ≃ₐ[k] Q} (hg : IsTrivialOnGraded w g) :
    IsTrivialOnGraded w g.symm := fun a ha => by
  have hb : g.symm a ≠ 0 := by simpa using ha
  have hw := hg.valuation_eq (g.symm a)
  have h := hg _ hb
  rw [AlgEquiv.apply_symm_apply] at hw h
  rwa [← hw, Valuation.map_sub_swap] at h

/-- The composition of automorphisms trivial on the graded ring is trivial on the graded ring. -/
theorem IsTrivialOnGraded.trans {g g' : Q ≃ₐ[k] Q} (hg : IsTrivialOnGraded w g)
    (hg' : IsTrivialOnGraded w g') : IsTrivialOnGraded w (g.trans g') := fun a ha => by
  have hga : g a ≠ 0 := by simpa using ha
  have : (g.trans g') a - a = (g' (g a) - g a) + (g a - a) := by
    rw [AlgEquiv.trans_apply]
    ring
  rw [this]
  refine w.map_add_lt ?_ (hg a ha)
  rw [← hg.valuation_eq a]
  exact hg' _ hga

end Isometry

section Hull

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P]
  {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {M B₀ : IntermediateField k K} {m : ℕ}
  (H : PolydiscHull w η M B₀ m)

/-- The sup norm of `ex(h)` on the closed unit polydisc is `|η(h)|`. -/
theorem PolydiscHull.unitNorm_ex (h : M) : unitNorm w (H.ex h) = w (η h) := by
  unfold unitNorm
  refine le_antisymm (gaussNorm_le_of_forall_le (by positivity) fun u => ?_) ?_
  · rw [gaussTerm_one]
    exact_mod_cast H.valuation_coeff_le h u
  · have hb : IsUnitBounded w (H.ex h) := (H.isUnitRestricted h).isGaussBounded fun _ => one_pos
    have := IsGaussBounded.gaussTerm_le hb 0
    rwa [gaussTerm_one, coeff_zero_eq_constantCoeff_apply, H.constantCoeff_ex] at this

variable {H}

/-- An automorphism carrying `η` to the values of the hull at a point fixes `η(B₀)`. -/
theorem PolydiscHull.map_eq_of_mem {E : BigIsometricExtension k w} {z : Fin m → E.Q}
    {g : E.Q ≃ₐ[k] E.Q}
    (hz : ∀ h : M, HasValueAt E.val z (MvPowerSeries.map (E.i : P →+* E.Q) (H.ex h))
      (g (E.i (η h))))
    {h : M} (hh : (h : K) ∈ B₀) : g (E.i (η h)) = E.i (η h) := by
  have hv := hz h
  rw [H.ex_of_mem h hh, MvPowerSeries.map_C] at hv
  exact hv.unique (hasValueAt_C z _)

/-- An automorphism trivial on the graded ring moves `η(h)`, for `h ≠ 0`, by less than
`|η(h)|`. -/
theorem PolydiscHull.valuation_sub_lt (E : BigIsometricExtension k w) {g : E.Q ≃ₐ[k] E.Q}
    (hg : IsTrivialOnGraded E.val g) {h : K} (hh : h ≠ 0) :
    E.val (g (E.i (η h)) - E.i (η h)) < w (η h) := by
  rw [← E.val_i]
  exact hg _ ((map_ne_zero _).2 ((map_ne_zero _).2 hh))

variable (H)

/-- The values of the hull at a point of the closed unit polydisc are the images of `η` under an
automorphism trivial on the graded ring, which fixes `η(B₀)`, moves every `η(h)`, `h ≠ 0`, by
less than `|η(h)|` and preserves the sup norms of the combinations of the `ex(h)`. -/
theorem PolydiscHull.exists_point (E : BigIsometricExtension k w) {z : Fin m → E.Q}
    (hz : ∀ l, E.val (z l) ≤ 1) :
    ∃ g : E.Q ≃ₐ[k] E.Q, IsTrivialOnGraded E.val g ∧
      (∀ h : M, HasValueAt E.val z (MvPowerSeries.map (E.i : P →+* E.Q) (H.ex h))
        (g (E.i (η h)))) ∧
      (∀ h : M, (h : K) ∈ B₀ → g (E.i (η h)) = E.i (η h)) ∧
      (∀ h : M, h ≠ 0 → E.val (g (E.i (η h)) - E.i (η h)) < w (η h)) ∧
      ∀ (r : ℕ) (c : Fin r → E.Q) (h : Fin r → M),
        unitNorm E.val (∑ s, g (c s) • MvPowerSeries.map (E.i : P →+* E.Q) (H.ex (h s))) =
          unitNorm E.val (∑ s, c s • MvPowerSeries.map (E.i : P →+* E.Q) (H.ex (h s))) := by
  obtain ⟨g, hg, hval, hnorm⟩ := H.exists_equiv E z hz
  refine ⟨g, hg, hval, fun h hh => PolydiscHull.map_eq_of_mem hval hh, fun h hh => ?_, hnorm⟩
  exact PolydiscHull.valuation_sub_lt E hg fun h0 => hh (by exact_mod_cast h0)

/-- Homogeneity of hulls: for two points `z` and `z'` of the closed unit polydisc of a big
extension, with values `y(h) = ex(h)(z)` and `y'(h) = ex(h)(z')`, some automorphism trivial on the
graded ring sends `y` to `y'` and preserves the sup norms of the combinations of the `ex(h)`. -/
theorem PolydiscHull.exists_move (E : BigIsometricExtension k w) {z z' : Fin m → E.Q}
    (hz : ∀ l, E.val (z l) ≤ 1) (hz' : ∀ l, E.val (z' l) ≤ 1) {y y' : M → E.Q}
    (hy : ∀ h, HasValueAt E.val z (MvPowerSeries.map (E.i : P →+* E.Q) (H.ex h)) (y h))
    (hy' : ∀ h, HasValueAt E.val z' (MvPowerSeries.map (E.i : P →+* E.Q) (H.ex h)) (y' h)) :
    ∃ g : E.Q ≃ₐ[k] E.Q, IsTrivialOnGraded E.val g ∧ (∀ h, g (y h) = y' h) ∧
      ∀ (r : ℕ) (c : Fin r → E.Q) (h : Fin r → M),
        unitNorm E.val (∑ s, g (c s) • MvPowerSeries.map (E.i : P →+* E.Q) (H.ex (h s))) =
          unitNorm E.val (∑ s, c s • MvPowerSeries.map (E.i : P →+* E.Q) (H.ex (h s))) := by
  obtain ⟨g₁, hg₁, hval₁, hnorm₁⟩ := H.exists_equiv E z hz
  obtain ⟨g₂, hg₂, hval₂, hnorm₂⟩ := H.exists_equiv E z' hz'
  refine ⟨g₁.symm.trans g₂, hg₁.symm.trans hg₂, fun h => ?_, fun r c h => ?_⟩
  · rw [AlgEquiv.trans_apply, (hy h).unique (hval₁ h), AlgEquiv.symm_apply_apply]
    exact ((hy' h).unique (hval₂ h)).symm
  · simp only [AlgEquiv.trans_apply]
    rw [hnorm₂ r (fun s => g₁.symm (c s)) h, ← hnorm₁ r (fun s => g₁.symm (c s)) h]
    simp only [AlgEquiv.apply_symm_apply]

/-- Each variable is a combination `X_l = ∑_s c_s ex(h_s)` of the series of the hull. -/
theorem PolydiscHull.exists_sum_eq_X (l : Fin m) :
    ∃ (r : ℕ) (c : Fin r → P) (h : Fin r → M), ∑ s, c s • H.ex (h s) = X l := by
  obtain ⟨r, c, g, hg⟩ := Submodule.mem_span_set'.1 (H.X_mem_span l)
  choose h hh using fun s => (g s).2
  refine ⟨r, c, h, ?_⟩
  rw [← hg]
  simp only [hh]

/-- The orbit of a variable: if `X_l = ∑_s c_s ex(h_s)`, then `∑_s c_s η(h_s) = 0`, and over every
big extension `∑_s c_s g(η(h_s))` takes every value `ζ` of the closed unit disc as `g` runs over
the automorphisms trivial on the graded ring. -/
theorem PolydiscHull.exists_coord (l : Fin m) :
    ∃ (r : ℕ) (c : Fin r → P) (h : Fin r → M), ∑ s, c s • H.ex (h s) = X l ∧
      ∑ s, c s * η (h s) = 0 ∧
      ∀ (E : BigIsometricExtension k w) (ζ : E.Q), E.val ζ ≤ 1 → ∃ g : E.Q ≃ₐ[k] E.Q,
        IsTrivialOnGraded E.val g ∧ ∑ s, E.i (c s) * g (E.i (η (h s))) = ζ := by
  classical
  obtain ⟨r, c, h, hX⟩ := H.exists_sum_eq_X l
  refine ⟨r, c, h, hX, ?_, fun E ζ hζ => ?_⟩
  · have := congrArg constantCoeff hX
    simpa [map_sum, smul_eq_C_mul, H.constantCoeff_ex] using this
  set z : Fin m → E.Q := Pi.single l ζ
  have hz : ∀ l', E.val (z l') ≤ 1 := fun l' => by
    by_cases hl : l' = l
    · subst hl
      simpa [z] using hζ
    · simp [z, hl]
  obtain ⟨g, hg, hval, -⟩ := H.exists_equiv E z hz
  refine ⟨g, hg, ?_⟩
  have hsum : HasValueAt E.val z
      (∑ s, C (E.i (c s)) * MvPowerSeries.map (E.i : P →+* E.Q) (H.ex (h s)))
      (∑ s, E.i (c s) * g (E.i (η (h s)))) :=
    HasValueAt.sum fun s _ => (hval (h s)).C_mul _
  have hmap : ∑ s, C (E.i (c s)) * MvPowerSeries.map (E.i : P →+* E.Q) (H.ex (h s)) =
      (X l : MvPowerSeries (Fin m) E.Q) := by
    rw [← MvPowerSeries.map_X (E.i : P →+* E.Q) l, ← hX, map_sum]
    simp only [smul_eq_C_mul, map_mul, MvPowerSeries.map_C]
    rfl
  rw [hmap] at hsum
  have := hsum.unique (hasValueAt_X z l)
  simpa [z] using this

/-- Each variable has an orbit with uncountably many residues: if `X_l = ∑_s c_s ex(h_s)`, then
over every big extension there are uncountably many values of `∑_s c_s g(η(h_s))`, for
automorphisms `g` trivial on the graded ring, with pairwise differences of absolute value `1`. -/
theorem PolydiscHull.exists_uncountable_orbit (l : Fin m) :
    ∃ (r : ℕ) (c : Fin r → P) (h : Fin r → M), ∑ s, c s • H.ex (h s) = X l ∧
      ∀ E : BigIsometricExtension k w, ∃ T : Set E.Q, ¬ T.Countable ∧
        T.Pairwise (fun x y => E.val (x - y) = 1) ∧
        ∀ x ∈ T, ∃ g : E.Q ≃ₐ[k] E.Q, IsTrivialOnGraded E.val g ∧
          ∑ s, E.i (c s) * g (E.i (η (h s))) = x := by
  obtain ⟨r, c, h, hX, -, horbit⟩ := H.exists_coord l
  refine ⟨r, c, h, hX, fun E => ?_⟩
  obtain ⟨T, hT, hT1, hTp⟩ := E.isLarge.exists_uncountable_pairwise
  exact ⟨T, hT, hTp, fun x hx => horbit E x (hT1 x hx).le⟩

end Hull

section Constant

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P]
  {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {M B₀ : IntermediateField k K} {m : ℕ}

/-- The sup norm of a constant on the closed unit polydisc is its absolute value. -/
theorem unitNorm_C {Q σ : Type*} [Field Q] (v : Valuation Q ℝ≥0) (x : Q) :
    unitNorm v (C x : MvPowerSeries σ Q) = v x := by
  unfold unitNorm
  rw [gaussNorm_C (r := 1) fun _ => one_pos]
  rfl

variable (η M m) in
/-- The constant expansion `h ↦ η(h)` of the elements of `M` in `m` variables. -/
def constEx : M →ₐ[k] MvPowerSeries (Fin m) P where
  toRingHom := (C : P →+* MvPowerSeries (Fin m) P).comp (η.comp M.val).toRingHom
  commutes' c := by simp [MvPowerSeries.algebraMap_apply]

theorem constEx_apply (h : M) : constEx η M m h = C (η h) :=
  rfl

/-- In no variables, the constant expansion is a polydisc hull of every subfield over every
subfield: the automorphism of the only point is the identity. -/
def PolydiscHull.const [IsEmpty (Fin m)] : PolydiscHull w η M B₀ m where
  ex := constEx η M m
  isUnitRestricted h := by
    have := isGaussRestricted_coe (v := seminormOfValuation w (RingHom.id P)) (r := 1)
      (MvPolynomial.C (η h) : MvPolynomial (Fin m) P)
    rwa [MvPolynomial.coe_C] at this
  constantCoeff_ex h := by rw [constEx_apply, constantCoeff_C]
  valuation_coeff_lt _ _ u hu := absurd (Subsingleton.elim u 0) hu
  ex_of_mem _ _ := rfl
  X_mem_span l := isEmptyElim l
  exists_equiv E z _ := ⟨AlgEquiv.refl, isTrivialOnGraded_refl,
    fun h => by simpa [constEx_apply] using hasValueAt_C (w := E.val) z (E.i (η h)),
    fun _ _ _ => rfl⟩
  unitNorm_invariant E g hg r c h := by
    have key : ∀ d : Fin r → E.Q,
        ∑ s, d s • MvPowerSeries.map (E.i : P →+* E.Q) (constEx η M m (h s)) =
          C (∑ s, d s * E.i (η (h s))) := fun d => by
      rw [map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [constEx_apply, MvPowerSeries.map_C, smul_eq_C_mul, map_mul]
      rfl
    rw [key, key, unitNorm_C, unitNorm_C]
    have hfix : ∀ s, g (E.i (η (h s))) = E.i (η (h s)) := fun s => hg.2 _ ⟨h s, rfl⟩
    have : ∑ s, g (c s) * E.i (η (h s)) = g (∑ s, c s * E.i (η (h s))) := by
      simp only [map_sum, map_mul, hfix]
    rw [this, hg.1]

end Constant

end Hull

namespace Model

open Hull PowerSeriesModel

variable (k : Type u) [Field k] (p : ℕ)

/-- **Hulls of a model** (item F20, part 2). Over a large field, a model `S` at level `j` with
fibre coordinates has, after passing to a big isometric extension `E` and the base change `S'` of
`S` to `E`, for every `π` with `0 < |π| < 1`, a polydisc hull of its subfield `M` over the base
field `k(t_0, ..., t_{j-1})` in `n - j` variables, which lies over the restriction of the virtual
coordinates of `S'` to the fibre over the origin shrunk to radius `|π|`
(`Singularity.Model.PowerSeriesModel.IsFibreHull`).

The shrinking is needed. A hull over a family `Ψ` forces, for each `h ≠ 0`, one bound below
`|η(h)|` for all nonconstant coefficients of `Ψ(h)`: the nonconstant part of `ex(h)` is restricted
with coefficients below `|η(h)|`, so its largest coefficient is attained, and substituting a unit
polydisc automorphism fixing the origin does not increase coefficients. The same bound follows
from homogeneity, by evaluating at a generic point. Virtual coordinates only bound these
coefficients by `|η(h)|`, and a model may reach this bound in the fibre directions. Shrunk to a
radius `|π| < 1` the coefficients are at most `|π| |η(h)|` and tend to `0`.

The hypotheses matter: with `M = B₀` and `m ≥ 1`, every `ex(h)` is a constant, so no variable is
in their span and `M` has no hull over `B₀` in `m` variables. Here `M` contains `t_j, ..., t_{n-1}`,
which are algebraically independent over the base field. Two stronger forms are not claimed. A
hull over `P` itself would need more than the model gives, and a hull of `K` extending the hull of
`M` would force the fibre restriction of `Φ(g^(p^a))` to be a `p^a`-th power for every `g ∈ K`,
which a model on a proper subfield `M` need not satisfy. The level data take the hull of `K` from
their hull setting instead. For `j ≥ n` there are no fibre variables and the constant hulls work
(`Singularity.Model.exists_hull_baseChange_of_le`). -/
def ExistsHullOfModel : Prop :=
  ∀ (K : Type u) [Field K] [CharP K p] [Algebra k K] (v : Valuation K ℝ≥0) {n : ℕ}
    (t : Fin n → K) (s j : ℕ), StateFrame k p v t s → s ≤ j →
    ∀ (P : Type u) [Field P] [Algebra k P] (w : Valuation P ℝ≥0) (η : K →ₐ[k] P),
      IsLargeValuedField k w → (∀ g, w (η g) = v g) →
      ∀ S : PowerSeriesModel p w η t j, S.HasFibreCoordinates →
        ∃ (E : BigIsometricExtension k w) (S' : PowerSeriesModel p E.val (E.i.comp η) t j),
          S.IsBaseChange E S' ∧ ∀ π : E.Q, 0 < E.val π → E.val π < 1 →
            ∃ H : PolydiscHull E.val (E.i.comp η) S'.M (baseField k t j) (n - j),
              S'.IsFibreHull π H

variable {k p}

/-- The model `S` mapped along the embedding of a big isometric extension `E` is a base change of
`S` to `E`. -/
theorem PowerSeriesModel.isBaseChange_map {K P : Type u} [Field K] [Field P] [Algebra k K]
    [Algebra k P] {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K}
    (S : PowerSeriesModel p w η t j) (E : BigIsometricExtension k w) :
    S.IsBaseChange E (S.map E.i E.val_i) := by
  refine ⟨rfl, fun h h' hh => ?_⟩
  obtain rfl : h' = h := Subtype.ext hh
  exact mapAlgHom_apply _ _

/-- At a level `j ≥ n` there are no fibre variables, and the constant expansion is a hull of the
model over the base field, over the restriction of the virtual coordinates of the model to the
fibre. -/
theorem exists_hull_of_le {K P : Type u} [Field K] [Field P] [Algebra k K] [Algebra k P]
    {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K} (hj : n ≤ j)
    (S : PowerSeriesModel p w η t j) :
    ∀ π : P, ∃ H : PolydiscHull w η S.M (baseField k t j) (n - j), S.IsFibreHull π H := by
  have : IsEmpty (Fin (n - j)) := ⟨fun l => by have := l.2; omega⟩
  have : IsEmpty (FibreIndex n j) := ⟨fun l => by have := l.1.2; have := l.2; omega⟩
  refine fun π => ⟨PolydiscHull.const, Equiv.equivOfIsEmpty _ _, constEx η S.M (n - j),
    ⟨X, ⟨fun a => isEmptyElim a, fun a => isEmptyElim a, ?_⟩, fun l => isEmptyElim l,
      fun h => congrFun subst_self _⟩, fun h I => ?_⟩
  · rw [Matrix.det_isEmpty, map_one]
  · obtain rfl : I = 0 := Subsingleton.elim _ _
    rw [map_zero, pow_zero, one_mul, Finsupp.mapDomain_zero, coeff_zero_eq_constantCoeff_apply,
      coeff_zero_eq_constantCoeff_apply, constEx_apply, constantCoeff_C, S.constantCoeff_Φ]

/-- At a level `j ≥ n`, over a large field, the conclusion of `Singularity.Model.ExistsHullOfModel`
holds with the large field itself as the big extension and the model mapped to it as the base
change. -/
theorem exists_hull_baseChange_of_le {K P : Type u} [Field K] [Field P] [Algebra k K]
    [Algebra k P] {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K} (hj : n ≤ j)
    (hP : IsLargeValuedField k w) (S : PowerSeriesModel p w η t j) :
    ∃ (E : BigIsometricExtension k w) (S' : PowerSeriesModel p E.val (E.i.comp η) t j),
      S.IsBaseChange E S' ∧ ∀ π : E.Q, 0 < E.val π → E.val π < 1 →
        ∃ H : PolydiscHull E.val (E.i.comp η) S'.M (baseField k t j) (n - j),
          S'.IsFibreHull π H := by
  let E := BigIsometricExtension.self hP
  exact ⟨E, S.map E.i E.val_i, S.isBaseChange_map E,
    fun π _ _ => exists_hull_of_le hj (S.map E.i E.val_i) π⟩

end Model

end Singularity
