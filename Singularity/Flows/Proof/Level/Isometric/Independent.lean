/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.IsometricDefs
import Singularity.Flows.Proof.Level.Isometric.SupField

/-!
# Independent coordinates of a full hull

This file is step F26-10 of item F26 of the plan for Statement F (issue #1434), the step
`Singularity.Model.FullHullIndependentCoordinates`: a full hull that is not contracted has
independent coordinates.

Let `(Q, w)` be a valued field with valuation ring `O` and residue field `κ`, and let
`v_1, ..., v_r` be series in `m` variables over `Q` with integral coefficients, such that every
variable `X_l` is an integral polynomial in the `v_s` up to coefficients of absolute value below
`1`. The reductions `v̄_s` in `κ[[X]]` then generate a subalgebra `A` that contains every `X_l`, so
`A` is a domain of transcendence degree at least `m` over `κ`. A transcendence basis of `A` inside
the set of the `v̄_s` has at least `m` members, and `m` of them give indices `e : Fin m → Fin r`
with `v̄ ∘ e` algebraically independent over `κ`. For a polynomial `G ≠ 0` over `Q`, scale by a
coefficient `c` of maximal absolute value: `c⁻¹ G` has integral coefficients and a nonzero
reduction, so its value at `v̄ ∘ e` is not `0`, and some coefficient of `(c⁻¹ G)(v ∘ e)` has
absolute value `1`. Since all coefficients of `G(v ∘ e)` have absolute value at most `|c|`, its sup
norm is `|c|`, which bounds every coefficient of `G`.

## Main results

* `Singularity.Model.exists_independent_of_reduction`: the independent coordinates over any valued
  field.
* `Singularity.Model.fullHullIndependentCoordinates`: the step `FullHullIndependentCoordinates`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

noncomputable section

namespace Singularity

open MvPowerSeries NNReal Polydisc

namespace Model

section Reduction

variable {Q : Type u} [Field Q] (w : Valuation Q ℝ≥0)

/-- Mapping coefficients commutes with evaluating a polynomial at power series. -/
theorem map_aeval_mvPowerSeries {R S ι σ : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (v : ι → MvPowerSeries σ R) (G : MvPolynomial ι R) :
    MvPowerSeries.map φ (MvPolynomial.aeval v G) =
      MvPolynomial.aeval (MvPowerSeries.map φ ∘ v) (MvPolynomial.map φ G) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_map,
    MvPolynomial.hom_eval₂]
  congr 1
  ext a : 1
  simp [MvPowerSeries.algebraMap_apply]

/-- A series with integral coefficients comes from a series over the valuation ring. -/
theorem exists_map_valuationSubring_eq {σ : Type*} (f : MvPowerSeries σ Q)
    (hf : ∀ u, w (coeff u f) ≤ 1) :
    ∃ f' : MvPowerSeries σ w.valuationSubring,
      MvPowerSeries.map w.valuationSubring.subtype f' = f := by
  refine ⟨fun u => ⟨coeff u f, (Valuation.mem_valuationSubring_iff w _).2 (hf u)⟩, ?_⟩
  ext u
  rfl

/-- A polynomial with integral coefficients comes from a polynomial over the valuation ring. -/
theorem exists_mvPolynomial_map_valuationSubring_eq {σ : Type*} (G : MvPolynomial σ Q)
    (hG : ∀ u, w (G.coeff u) ≤ 1) :
    ∃ G' : MvPolynomial σ w.valuationSubring,
      MvPolynomial.map w.valuationSubring.subtype G' = G := by
  classical
  refine ⟨∑ u ∈ G.support, MvPolynomial.monomial u
    ⟨G.coeff u, (Valuation.mem_valuationSubring_iff w _).2 (hG u)⟩, ?_⟩
  rw [map_sum]
  simp only [MvPolynomial.map_monomial]
  exact G.support_sum_monomial_coeff

/-- An element of the valuation ring with nonzero residue has absolute value `1`. -/
private theorem valuation_eq_one_of_residue_ne_zero {a : w.valuationSubring}
    (ha : IsLocalRing.residue w.valuationSubring a ≠ 0) : w (a : Q) = 1 := by
  have hu : IsUnit a := by
    by_contra h
    exact ha ((IsLocalRing.residue_eq_zero_iff a).2 ((IsLocalRing.mem_maximalIdeal a).2 h))
  exact (Valuation.integer.integers w).one_of_isUnit hu

/-- **Independent coordinates from the reduction** (step F26-10). Let `v_1, ..., v_r` be series
in `m` variables over a valued field `(Q, w)` with integral coefficients such that every variable
`X_l` is an integral polynomial in the `v_s` up to coefficients of absolute value below `1`. Then
some `m` of the `v_s` are independent on the unit polydisc: every coefficient of a polynomial `G`
is at most the sup norm of `G` evaluated at them. -/
theorem exists_independent_of_reduction {m r : ℕ} (v : Fin r → MvPowerSeries (Fin m) Q)
    (hv : ∀ s u, w (coeff u (v s)) ≤ 1)
    (hX : ∀ l, ∃ G : MvPolynomial (Fin r) Q, (∀ u, w (G.coeff u) ≤ 1) ∧
      ∀ u, w (coeff u ((X l : MvPowerSeries (Fin m) Q) - MvPolynomial.aeval v G)) < 1) :
    ∃ e : Fin m → Fin r, ∀ (G : MvPolynomial (Fin m) Q) (u : Fin m →₀ ℕ),
      (w (G.coeff u) : ℝ) ≤ unitNorm w (MvPolynomial.aeval (v ∘ e) G) := by
  classical
  set O := w.valuationSubring with hO
  let κ := IsLocalRing.ResidueField O
  let π : O →+* κ := IsLocalRing.residue O
  let ι : O →+* Q := O.subtype
  have hres : ∀ a : O, w (ι a) < 1 → π a = 0 := fun a ha => by
    by_contra h
    have h1 : w (ι a) = 1 := valuation_eq_one_of_residue_ne_zero w h
    exact lt_irrefl (1 : ℝ≥0) (h1 ▸ ha)
  choose v' hv' using fun s => exists_map_valuationSubring_eq w (v s) (hv s)
  have hvfun : v = MvPowerSeries.map ι ∘ v' := funext fun s => (hv' s).symm
  let vb : Fin r → MvPowerSeries (Fin m) κ := MvPowerSeries.map π ∘ v'
  set S := Algebra.adjoin κ (Set.range vb) with hS
  -- The reductions generate every variable.
  have hXmem : ∀ l, (X l : MvPowerSeries (Fin m) κ) ∈ S := by
    intro l
    obtain ⟨G, hG, hlt⟩ := hX l
    obtain ⟨G', rfl⟩ := exists_mvPolynomial_map_valuationSubring_eq w G hG
    have hD : MvPowerSeries.map π (X l - MvPolynomial.aeval v' G') = 0 := by
      ext u
      rw [coeff_map, map_zero]
      apply hres
      have h := hlt u
      rwa [hvfun, ← map_aeval_mvPowerSeries, ← MvPowerSeries.map_X ι l, ← map_sub,
        coeff_map] at h
    rw [map_sub, MvPowerSeries.map_X, map_aeval_mvPowerSeries, sub_eq_zero] at hD
    rw [hD, hS, Algebra.adjoin_range_eq_range_aeval]
    exact ⟨_, rfl⟩
  -- The subalgebra generated by the reductions.
  let vA : Fin r → S := fun s => ⟨vb s, Algebra.subset_adjoin ⟨s, rfl⟩⟩
  have htop : Algebra.adjoin κ (Set.range vA) = ⊤ := by
    apply Subalgebra.map_injective (f := S.val) Subtype.val_injective
    rw [← Algebra.adjoin_image, ← Set.range_comp, Algebra.map_top, Subalgebra.range_val]
    rfl
  have : Algebra.IsAlgebraic (Algebra.adjoin κ (Set.range vA)) S :=
    ⟨fun x => isAlgebraic_algebraMap (R := Algebra.adjoin κ (Set.range vA)) (A := S)
      ⟨x, htop ▸ Algebra.mem_top⟩⟩
  obtain ⟨B, -, hBt, hB⟩ := exists_isTranscendenceBasis_between (R := κ) ∅ (Set.range vA)
    (Set.empty_subset _) ((algebraicIndependent_empty_iff κ S).2 (algebraMap κ S).injective)
  -- The variables are independent in the subalgebra.
  have hXind : AlgebraicIndependent κ (X : Fin m → MvPowerSeries (Fin m) κ) := by
    have h : ∀ G : MvPolynomial (Fin m) κ,
        MvPolynomial.aeval (X : Fin m → MvPowerSeries (Fin m) κ) G =
          (G : MvPowerSeries (Fin m) κ) := fun G => by
      induction G using MvPolynomial.induction_on with
      | C a => simp [MvPowerSeries.algebraMap_apply]
      | add p q hp hq => simp [hp, hq]
      | mul_X p i hp => simp [hp]
    show Function.Injective _
    intro G G' hG
    refine MvPolynomial.coe_injective (σ := Fin m) (R := κ) ?_
    rw [← h, ← h]
    exact hG
  have hXA : AlgebraicIndependent κ (fun l => (⟨X l, hXmem l⟩ : S)) :=
    AlgebraicIndependent.of_comp S.val hXind
  have hcard := hXA.lift_cardinalMk_le_trdeg
  rw [← hB.cardinalMk_eq_trdeg] at hcard
  obtain ⟨emb⟩ := Cardinal.lift_mk_le'.1 hcard
  choose e he using fun l => hBt (emb l).2
  have hind : AlgebraicIndependent κ (vb ∘ e) := by
    have h1 : vA ∘ e = ((↑) : B → S) ∘ emb := funext fun l => he l
    have h2 : AlgebraicIndependent κ (vA ∘ e) := h1 ▸ hB.1.comp emb emb.injective
    exact h2.map' (f := S.val) Subtype.val_injective
  refine ⟨e, fun G u => ?_⟩
  by_cases hG0 : G = 0
  · subst hG0
    simpa using unitNorm_nonneg (w := w) (MvPolynomial.aeval (v ∘ e) (0 : MvPolynomial _ Q))
  -- A coefficient of maximal absolute value.
  obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 hG0
  obtain ⟨u₀, hu₀, hmax⟩ := G.support.exists_max_image (fun u => w (G.coeff u))
    ⟨d, MvPolynomial.mem_support_iff.2 hd⟩
  set c := G.coeff u₀ with hc
  have hc0 : c ≠ 0 := MvPolynomial.mem_support_iff.1 hu₀
  have hwc : 0 < w c := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hc0)
  have hmax' : ∀ u, w (G.coeff u) ≤ w c := fun u => by
    by_cases hu : u ∈ G.support
    · exact hmax u hu
    · rw [MvPolynomial.notMem_support_iff.1 hu, map_zero]
      exact zero_le
  -- The scaled polynomial and its lift to the valuation ring.
  set H := MvPolynomial.C c⁻¹ * G with hH
  have hHint : ∀ u, w (H.coeff u) ≤ 1 := fun u => by
    rw [hH, MvPolynomial.coeff_C_mul, map_mul, map_inv₀, inv_mul_le_iff₀ hwc, mul_one]
    exact hmax' u
  obtain ⟨H', hH'⟩ := exists_mvPolynomial_map_valuationSubring_eq w H hHint
  have hH'0 : ι (H'.coeff u₀) = 1 := by
    rw [← MvPolynomial.coeff_map, hH', hH, MvPolynomial.coeff_C_mul, ← hc, inv_mul_cancel₀ hc0]
  have hH'1 : H'.coeff u₀ = 1 := Subtype.ext hH'0
  have hne : MvPolynomial.map π H' ≠ 0 := fun h => by
    have := congrArg (fun F : MvPolynomial (Fin m) κ => F.coeff u₀) h
    rw [MvPolynomial.coeff_map, hH'1, map_one] at this
    simp at this
  set F' := MvPolynomial.aeval (v' ∘ e) H' with hF'
  have hFne : MvPowerSeries.map π F' ≠ 0 := by
    rw [hF', map_aeval_mvPowerSeries]
    exact fun h => hne ((injective_iff_map_eq_zero (MvPolynomial.aeval (R := κ) (vb ∘ e))).1 hind _ h)
  obtain ⟨u₁, hu₁⟩ := (MvPowerSeries.ne_zero_iff_exists_coeff_ne_zero _).1 hFne
  rw [coeff_map] at hu₁
  have hw1 : w (ι (coeff u₁ F')) = 1 := valuation_eq_one_of_residue_ne_zero w hu₁
  -- The coefficients of `G(v ∘ e)`.
  have hcoeff : ∀ t, coeff t (MvPolynomial.aeval (v ∘ e) G) = c * ι (coeff t F') := fun t => by
    have hGH : G = MvPolynomial.C c * H := by
      rw [hH, ← mul_assoc, ← MvPolynomial.C_mul, mul_inv_cancel₀ hc0, MvPolynomial.C_1, one_mul]
    rw [hGH, map_mul, MvPolynomial.aeval_C, ← hH', hvfun, Function.comp_assoc,
      ← map_aeval_mvPowerSeries, ← hF', MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply, coeff_C_mul, coeff_map]
  have hbound : ∀ t, (w (coeff t (MvPolynomial.aeval (v ∘ e) G)) : ℝ) ≤ w c := fun t => by
    rw [hcoeff, map_mul]
    have : w (ι (coeff t F')) ≤ 1 := (Valuation.mem_valuationSubring_iff w _).1 (coeff t F').2
    exact_mod_cast mul_le_of_le_one_right (zero_le) this
  have hbdd : IsUnitBounded w (MvPolynomial.aeval (v ∘ e) G) := isUnitBounded_of_forall hbound
  calc (w (G.coeff u) : ℝ) ≤ w c := by exact_mod_cast hmax' u
    _ = w (coeff u₁ (MvPolynomial.aeval (v ∘ e) G)) := by
      rw [hcoeff, map_mul, hw1, mul_one]
    _ ≤ unitNorm w (MvPolynomial.aeval (v ∘ e) G) := hbdd.coeff_le u₁

end Reduction

variable (k : Type u) [Field k] (p : ℕ)

/-- **Independent coordinates** (step F26-10). A full hull that is not contracted has independent
coordinates: some `n - j` of the combinations `v_s` of `FullHull.IsNonContracted` serve
(`Singularity.Model.exists_independent_of_reduction`). -/
theorem fullHullIndependentCoordinates : FullHullIndependentCoordinates k p := by
  intro K _ _ _ _ n _ _ j _ P _ _ _ _ _ _ _ _ _ E _ L Y Z hN
  obtain ⟨r, y, hy, hX⟩ := hN
  obtain ⟨e, he⟩ := exists_independent_of_reduction E.val y (fun s u => (hy s).2 u) hX
  exact ⟨y ∘ e, fun l => hy (e l), he⟩

end Model

end Singularity
