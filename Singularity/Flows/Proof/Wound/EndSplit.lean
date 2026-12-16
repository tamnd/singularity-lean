/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Inputs
import Singularity.Flows.Proof.Level.AffineChange
import Singularity.Flows.Proof.Level.Hull
import Singularity.Flows.Proof.Polydisc.Reduction

/-!
# The split of the end of the descent

This file states three parts of item F33 of the plan for Statement F (issue #1434), the generic
orbit class that the first and the third give, and assembles `Singularity.Model.NotWoundAtEnd` from
the generic orbit class and the second part.

Throughout, `Y` is level data of the kind `top` at the level `s < n` of the state frame, `T` is
its tangent setting, with the expansion `Φ` of `K` in the `n` tangent variables, and `H` is its
polydisc hull of `K` over the base field in `n - s` variables.

## Tangent norms

An automorphism `g` of `P` preserves tangent norms
(`Singularity.Hull.TangentSetting.PreservesTangentNorm`) when it keeps the sup norm of every
combination `∑_a c_a Φ(h_a)` with coefficients `c_a ∈ P` after `g` is applied to the
coefficients. These automorphisms form a group. The hull combinations `∑_a c_a ex(h_a)` are the
tangent ones after substitution along the lift of `T`, so their sup norms are at most the tangent
norms.

## The three parts

The three parts are open hypotheses. The first and the third are asked at the level `s < n` of a
state frame, as `Singularity.Model.NotWoundAtEnd` is.

* `Singularity.Model.IntegralClassOfWound`: a wound frame gives a separating flow or a combination
  `f = ∑_a c_a ex(h_a)` whose tangent norm is at most `1`, whose coefficients are integral, and
  which has a coefficient of absolute value `1` at a nonzero exponent.
* `Singularity.Model.FiniteOrbitResidues`: there is a separating flow, or for a group `Γ` of
  automorphisms of `P` that are trivial on the graded ring, preserve tangent norms and fix the
  images of `t_m`, `m < s`, the values `∑_a g(c_a) η(h_a)`, `g ∈ Γ`, of a combination of tangent
  norm at most `1` fall into finitely many residue classes.
* `Singularity.Model.ReachableGenericPoint`: for a combination `f` as in the first part and a
  finite set `S`, there are a point `z` of the closed unit polydisc and an automorphism `g` of `P`,
  trivial on the graded ring and preserving tangent norms, with `g(η(h)) = ex(h)(z)` for all `h`,
  such that every value of `f` at `z` has distance at least `1` from `S`.

The working target is `Singularity.Model.GenericOrbitClass`, an open hypothesis that does not read
the hull: a wound frame gives a separating flow or a combination of tangent norm at most `1` whose
values `∑_a g(c_a) η(h_a)` leave every finite set, as `g` runs over the automorphisms that are
trivial on the graded ring, preserve tangent norms and fix the images of `t_m`, `m < s`.

## Main results

* `Singularity.Model.genericOrbitClass_of_split`: the first and the third part give the generic
  orbit class, through the inverse of the automorphism of the third part.
* `Singularity.Model.notWoundAtEnd_of_genericOrbitClass`: the second part and the generic orbit
  class give `NotWoundAtEnd`, since the group of the second part contains the automorphism of the
  generic orbit class.
* `Singularity.Model.notWoundAtEnd_of_split`: the three parts give `NotWoundAtEnd`, as the composite
  of the two results above. In the first, for `f` from the first part and a finite set `S`, the
  third part gives `z` and `g`. The automorphism `g` fixes `η(t_m)`, since `ex(t_m)` is the
  constant `η(t_m)`. The value `y = f(z)` is integral and has distance at least `1` from `S`, while
  `|g⁻¹(y) - y| < 1`, so `g⁻¹(y) = ∑_a g⁻¹(c_a) η(h_a)` has distance at least `1` from `S` as well.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

universe u

noncomputable section

namespace Singularity

namespace Hull

namespace TangentSetting

open Polydisc

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  [ExpChar P p] {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n n' j : ℕ}
  (T : TangentSetting p w η n n' j)

/-- The automorphism `g` of `P` preserves tangent norms: for all coefficients `c_a ∈ P` and
`h_a ∈ K`, the sup norm of `∑_a g(c_a) Φ(h_a)` on the closed unit polydisc is that of
`∑_a c_a Φ(h_a)`. -/
def PreservesTangentNorm (g : P ≃ₐ[k] P) : Prop :=
  ∀ (r : ℕ) (c : Fin r → P) (h : Fin r → K),
    unitNorm w (∑ a, g (c a) • T.Φ (h a)) = unitNorm w (∑ a, c a • T.Φ (h a))

/-- The identity preserves tangent norms. -/
theorem preservesTangentNorm_refl : T.PreservesTangentNorm AlgEquiv.refl := fun _ _ _ => rfl

variable {T}

/-- Automorphisms preserving tangent norms are closed under composition. -/
theorem PreservesTangentNorm.trans {g g' : P ≃ₐ[k] P} (hg : T.PreservesTangentNorm g)
    (hg' : T.PreservesTangentNorm g') : T.PreservesTangentNorm (g.trans g') := fun r c h => by
  simp only [AlgEquiv.trans_apply]
  exact (hg' r (fun a => g (c a)) h).trans (hg r c h)

/-- Automorphisms preserving tangent norms are closed under inverses. -/
theorem PreservesTangentNorm.symm {g : P ≃ₐ[k] P} (hg : T.PreservesTangentNorm g) :
    T.PreservesTangentNorm g.symm := fun r c h => by
  have := hg r (fun a => g.symm (c a)) h
  simp only [AlgEquiv.apply_symm_apply] at this
  exact this.symm

end TangentSetting

end Hull

namespace Model

open Hull Polydisc PowerSeriesModel

variable (k : Type u) [Field k] (p : ℕ)

/-- **A nonconstant integral class** (item F33, first part; an open hypothesis). Over a perfect
field `k`, at the level `s < n` of the state frame, a wound frame of level data of the kind `top`
gives a separating flow of `(K, v)` or coefficients `c_a ∈ P` and `h_a ∈ K` such that
`∑_a c_a Φ(h_a)` has tangent norm at most `1` and the combination `f = ∑_a c_a ex(h_a)` of the
hull has integral coefficients and a coefficient of absolute value `1` at a nonzero exponent.
The separating flow is the first alternative of `Singularity.Model.NotWoundAtEnd`, so the
hypothesis is asked only where that input is.

Not vacuous: the second alternative fails for the empty combination and for every combination
whose hull series is constant, so it says that wound frames produce a class that moves on the unit
polydisc while staying integral. The class depends on the scale of the hull. On a contracted hull,
where `π X` with `|π| < 1` is substituted for the hull variables, every such combination has
nonconstant coefficients below `1`, so the second alternative is empty and the hypothesis reduces
to a wound frame giving a separating flow, which is as hard as `NotWoundAtEnd` itself. This is why
`Singularity.Model.GenericOrbitClass`, which does not read the hull, is the working target. -/
def IntegralClassOfWound : Prop :=
  ∀ [PerfectField k] (K : Type u) [Field K] [CharP K p] [Algebra k K] (v : Valuation K ℝ≥0)
    {n : ℕ} (t : Fin n → K) (s : ℕ) (hs : s ≤ n), StateFrame k p v t s → s < n →
    ∀ (P : Type u) [Field P] [Algebra k P] [ExpChar P p] (w : Valuation P ℝ≥0) (η : K →ₐ[k] P),
      (∀ g, w (η g) = v g) → ∀ Y : LevelData p w η t s hs .top,
        Y.T.toTangentSetting.OrthonormalPreserved →
        ∀ F : OrthonormalFlagFrame Y.T.toTangentSetting, F.IsWound →
          HasSeparatingFlow k v ∨ ∃ (r : ℕ) (c : Fin r → P) (h : Fin r → K),
            unitNorm w (∑ a, c a • Y.T.Φ (h a)) ≤ 1 ∧
            (∀ u, w (coeff u (∑ a, c a • Y.T.H.ex ⟨h a, trivial⟩)) ≤ 1) ∧
            ∃ u ≠ 0, w (coeff u (∑ a, c a • Y.T.H.ex ⟨h a, trivial⟩)) = 1

/-- **Finitely many residues on orbits** (item F33, second part). Over a perfect field `k`, at the
level `s < n` of the state frame, let `Y` be level data of the kind `top` whose model `S₀` has the
deck properties, with a wound frame. Let `Γ` be a group of automorphisms of `P` that are trivial
on the graded ring, preserve tangent norms and fix `η(t_m)` for `m < s`. If `∑_a c_a Φ(h_a)` has
tangent norm at most `1`, then there is a separating flow of `(K, v)`, or there is a finite set `S`
such that each value `∑_a g(c_a) η(h_a)`, `g ∈ Γ`, is within less than `1` of a point of `S`.
The intended proof reads the orbits in the residue field of the Gauss field in the base variables,
where the residues of the base members stay `p`-independent. The separating flow is the first
alternative of `Singularity.Model.NotWoundAtEnd`, so the consumer passes it through.

Not vacuous: `S` must be finite while `Γ` may be infinite, so the second alternative bounds the
residues of an orbit. For `Γ` trivial it holds with one point.

Model status: [G], no [D] model at j < n, since its level data always sit at level j = s < n.
Second line of defence: Statement F implies it. A state frame with `s < n` over a perfect `k` gives
the hypotheses of `Singularity.SeparatingFlowOver`, so Statement F gives the first disjunct
`HasSeparatingFlow k v`. -/
def FiniteOrbitResidues : Prop :=
  ∀ [PerfectField k] (K : Type u) [Field K] [CharP K p] [Algebra k K] (v : Valuation K ℝ≥0)
    {n : ℕ} (t : Fin n → K) (s : ℕ) (hs : s ≤ n), StateFrame k p v t s → s < n →
    ∀ (P : Type u) [Field P] [Algebra k P] [ExpChar P p] (w : Valuation P ℝ≥0) (η : K →ₐ[k] P),
      (∀ g, w (η g) = v g) → ∀ Y : LevelData p w η t s hs .top,
        Y.S₀.DeckProperties hs → Y.T.toTangentSetting.OrthonormalPreserved →
        ∀ F : OrthonormalFlagFrame Y.T.toTangentSetting, F.IsWound →
        ∀ Γ : Subgroup (P ≃ₐ[k] P), (∀ g ∈ Γ, IsTrivialOnGraded w g ∧
          Y.T.toTangentSetting.PreservesTangentNorm g ∧
          ∀ m : Fin s, g (η (t (Fin.castLE hs m))) = η (t (Fin.castLE hs m))) →
        ∀ {r : ℕ} (c : Fin r → P) (h : Fin r → K), unitNorm w (∑ a, c a • Y.T.Φ (h a)) ≤ 1 →
          HasSeparatingFlow k v ∨
            ∃ S : Finset P, ∀ g ∈ Γ, ∃ x ∈ S, w (∑ a, g (c a) * η (h a) - x) < 1

/-- **Reachable generic points** (item F33, third part; an open hypothesis). Let `Y` be level data
of the kind `top` at the level `s < n` of the state frame whose tangent setting preserves
orthonormality, and `f` a restricted series in the
`n - s` hull variables with integral coefficients and a coefficient of absolute value `1` at a
nonzero exponent. For every finite set `S ⊆ P` there are a point `z` of the closed unit polydisc
and an automorphism `g` of `P`, trivial on the graded ring and preserving tangent norms, with
`ex(h)(z) = g(η(h))` for all `h ∈ K`, such that every value of `f` at `z` has distance at least `1`
from every point of `S`.

Not vacuous: the reduction of `f` is a nonconstant polynomial, so the condition on `S` excludes
finitely many residue classes of values; the content is that such a `z` is reached by an
automorphism that also preserves tangent norms. For a constant `f` the conclusion fails as soon as
`S` contains the constant. -/
def ReachableGenericPoint : Prop :=
  ∀ (K : Type u) [Field K] [CharP K p] [Algebra k K] (v : Valuation K ℝ≥0) {n : ℕ}
    (t : Fin n → K) (s : ℕ) (hs : s ≤ n), StateFrame k p v t s → s < n →
    ∀ (P : Type u) [Field P] [Algebra k P] [ExpChar P p] (w : Valuation P ℝ≥0)
    (η : K →ₐ[k] P) (Y : LevelData p w η t s hs .top), Y.T.toTangentSetting.OrthonormalPreserved →
    ∀ f : MvPowerSeries (Fin (n - s)) P, IsUnitRestricted w f → (∀ u, w (coeff u f) ≤ 1) →
      (∃ u ≠ 0, w (coeff u f) = 1) → ∀ S : Finset P,
        ∃ (z : Fin (n - s) → P) (g : P ≃ₐ[k] P), (∀ l, w (z l) ≤ 1) ∧ IsTrivialOnGraded w g ∧
          Y.T.toTangentSetting.PreservesTangentNorm g ∧
          (∀ h : K, HasValueAt w z (Y.T.H.ex ⟨h, trivial⟩) (g (η h))) ∧
          ∀ x ∈ S, ∀ y, HasValueAt w z f y → 1 ≤ w (y - x)

/-- **A generic orbit class** (item F33; an open hypothesis). Over a perfect field `k`, at the
level `s < n` of the state frame, let `Y` be level data of the kind `top` whose model `S₀` has the
deck properties, with a wound frame. Then there is a separating flow of `(K, v)`, or coefficients
`c_a ∈ P` and `h_a ∈ K` such that `∑_a c_a Φ(h_a)` has tangent norm at most `1` and for every
finite set `S ⊆ P` there is an automorphism `g` of `P`, trivial on the graded ring, preserving
tangent norms and fixing `η(t_m)` for `m < s`, with `∑_a g(c_a) η(h_a)` at distance at least `1`
from every point of `S`. It follows from the first and the third part, and it does not read the
hull.

Not vacuous: for the empty combination every value is `0`, and `S = {0}` excludes it. If the
coefficients lie in `k`, or are fixed by every such `g`, the value does not depend on `g` and a
one-point set excludes it. So the second alternative asks for a class whose values meet infinitely
many balls of radius `1`.

Model status: [G], no [D] model at j < n, since its level data always sit at level j = s < n.
Second line of defence: Statement F implies it. A state frame with `s < n` over a perfect `k` gives
the hypotheses of `Singularity.SeparatingFlowOver`, so Statement F gives the first disjunct
`HasSeparatingFlow k v`. -/
def GenericOrbitClass : Prop :=
  ∀ [PerfectField k] (K : Type u) [Field K] [CharP K p] [Algebra k K] (v : Valuation K ℝ≥0)
    {n : ℕ} (t : Fin n → K) (s : ℕ) (hs : s ≤ n), StateFrame k p v t s → s < n →
    ∀ (P : Type u) [Field P] [Algebra k P] [ExpChar P p] (w : Valuation P ℝ≥0) (η : K →ₐ[k] P),
      (∀ g, w (η g) = v g) → ∀ Y : LevelData p w η t s hs .top,
        Y.S₀.DeckProperties hs → Y.T.toTangentSetting.OrthonormalPreserved →
        ∀ F : OrthonormalFlagFrame Y.T.toTangentSetting, F.IsWound →
          HasSeparatingFlow k v ∨ ∃ (r : ℕ) (c : Fin r → P) (h : Fin r → K),
            unitNorm w (∑ a, c a • Y.T.Φ (h a)) ≤ 1 ∧
            ∀ S : Finset P, ∃ g : P ≃ₐ[k] P, IsTrivialOnGraded w g ∧
              Y.T.toTangentSetting.PreservesTangentNorm g ∧
              (∀ m : Fin s, g (η (t (Fin.castLE hs m))) = η (t (Fin.castLE hs m))) ∧
              ∀ x ∈ S, 1 ≤ w (∑ a, g (c a) * η (h a) - x)

variable {k p}

/-- Combinations `∑_a c_a ex(h_a)` of the hull are restricted on the closed unit polydisc. -/
theorem isUnitRestricted_sum_smul_ex {K P : Type u} [Field K] [Algebra k K] [Field P]
    [Algebra k P] {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {M B₀ : IntermediateField k K} {m : ℕ}
    (H : PolydiscHull w η M B₀ m) {r : ℕ} (c : Fin r → P) (h : Fin r → M) :
    IsUnitRestricted w (∑ a, c a • H.ex (h a)) := by
  refine Finset.sum_induction _ (IsUnitRestricted w)
    (fun f g hf hg => hf.add (isNonarchimedean_seminormOfValuation w) (fun _ => one_pos) hg)
    ?_ fun a _ => ?_
  · have h0 := isGaussRestricted_coe (v := seminormOfValuation w (RingHom.id P))
      (r := (1 : Fin m → ℝ)) (0 : MvPolynomial (Fin m) P)
    rwa [MvPolynomial.coe_zero] at h0
  · have hC := isGaussRestricted_coe (v := seminormOfValuation w (RingHom.id P))
      (r := (1 : Fin m → ℝ)) (MvPolynomial.C (c a) : MvPolynomial (Fin m) P)
    rw [MvPolynomial.coe_C] at hC
    rw [smul_eq_C_mul]
    exact hC.mul (isNonarchimedean_seminormOfValuation w) (fun _ => one_pos)
      (H.isUnitRestricted (h a))

/-- **A generic orbit class from the first and the third part** (item F33). For `f` from the first
part and a finite set `S`, the third part gives `z` and `g`; the value `y = f(z)` is integral and
far from `S`, and `g⁻¹(y) = ∑_a g⁻¹(c_a) η(h_a)` is within less than `1` of `y`. -/
theorem genericOrbitClass_of_split (h₁ : IntegralClassOfWound k p)
    (h₃ : ReachableGenericPoint k p) : GenericOrbitClass k p := by
  intro _ K _ _ _ v n t s hs hfr hsn P _ _ _ w η hη Y _ hO F hW
  obtain hsep | ⟨r, c, h, hc, hf1, hf0⟩ := h₁ K v t s hs hfr hsn P w η hη Y hO F hW
  · exact Or.inl hsep
  refine Or.inr ⟨r, c, h, hc, fun S => ?_⟩
  set f := ∑ a, c a • Y.T.H.ex ⟨h a, trivial⟩ with hf
  obtain ⟨z, g, hz, hg, hgT, hval, hfar⟩ :=
    h₃ K v t s hs hfr hsn P w η Y hO f (isUnitRestricted_sum_smul_ex Y.T.H c _) hf1 hf0 S
  -- `g` fixes the images of the base members, whose expansions are constant.
  have hfix : ∀ m : Fin s, g (η (t (Fin.castLE hs m))) = η (t (Fin.castLE hs m)) := by
    intro m
    have hmem : t (Fin.castLE hs m) ∈ Y.T.B₀ := by
      rw [Y.B₀_eq]
      exact IntermediateField.subset_adjoin k _ (Set.mem_image_of_mem t m.isLt)
    have h1 := hval (t (Fin.castLE hs m))
    rw [Y.T.H.ex_of_mem ⟨t (Fin.castLE hs m), trivial⟩ hmem] at h1
    exact h1.unique (hasValueAt_C z _)
  -- The value of `f` at `z` and its image under `g⁻¹`.
  set y := ∑ a, c a * g (η (h a)) with hy
  have hfy : HasValueAt w z f y := HasValueAt.sum fun a _ => by
    rw [smul_eq_C_mul]
    exact (hval (h a)).C_mul (c a)
  have hy1 : w y ≤ 1 := valuation_le_of_hasValueAt hz hfy hf1
  have hgy : g.symm y = ∑ a, g.symm (c a) * η (h a) := by
    simp only [hy, map_sum, map_mul, AlgEquiv.symm_apply_apply]
  have hmove : w (y - g.symm y) < 1 := by
    by_cases hy0 : y = 0
    · rw [hy0, map_zero, sub_zero, map_zero]
      exact one_pos
    rw [Valuation.map_sub_swap]
    exact (hg.symm y hy0).trans_le hy1
  refine ⟨g.symm, hg.symm, hgT.symm, fun m => ?_, fun x hxS => ?_⟩
  · rw [AlgEquiv.symm_apply_eq, hfix m]
  rw [← hgy]
  by_contra hlt
  have hclose : w (y - x) < 1 := by
    have hsum : y - x = (y - g.symm y) + (g.symm y - x) := by ring
    rw [hsum]
    exact w.map_add_lt hmove (not_le.1 hlt)
  exact absurd (hfar x hxS y hfy) (not_le.2 hclose)

/-- **No wound frame at the end, from a generic orbit class** (item F33). Finitely many residues on
orbits and a generic orbit class give `NotWoundAtEnd`: the automorphism of the generic orbit class
lies in the group of the second part, so its value is within less than `1` of the finite set. A
separating flow from either hypothesis is the first alternative of `NotWoundAtEnd`. -/
theorem notWoundAtEnd_of_genericOrbitClass (h₂ : FiniteOrbitResidues k p)
    (h₄ : GenericOrbitClass k p) : NotWoundAtEnd k p := by
  intro _ K _ _ _ v n t s hs hfr hsn P _ _ _ w η hη Y hD hO F
  refine (em F.IsWound).elim (fun hW => ?_) Or.inr
  obtain hsep | ⟨r, c, h, hc, hgen⟩ := h₄ K v t s hs hfr hsn P w η hη Y hD hO F hW
  · exact Or.inl hsep
  -- The group of automorphisms trivial on the graded ring, preserving tangent norms and fixing
  -- the images of the base members.
  let Γ : Subgroup (P ≃ₐ[k] P) :=
    { carrier := {g | IsTrivialOnGraded w g ∧ Y.T.toTangentSetting.PreservesTangentNorm g ∧
        ∀ m : Fin s, g (η (t (Fin.castLE hs m))) = η (t (Fin.castLE hs m))}
      mul_mem' := fun {a b} ha hb =>
        ⟨hb.1.trans ha.1, hb.2.1.trans ha.2.1, fun m => by
          rw [AlgEquiv.mul_apply, hb.2.2 m, ha.2.2 m]⟩
      one_mem' := ⟨isTrivialOnGraded_refl, Y.T.toTangentSetting.preservesTangentNorm_refl,
        fun _ => rfl⟩
      inv_mem' := fun {a} ha => by
        refine ⟨ha.1.symm, ha.2.1.symm, fun m => ?_⟩
        rw [AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq, ha.2.2 m] }
  obtain hsep | ⟨S, hS⟩ := h₂ K v t s hs hfr hsn P w η hη Y hD hO F hW Γ (fun _ hg => hg) c h hc
  · exact Or.inl hsep
  obtain ⟨g, hg, hgT, hfix, hfar⟩ := hgen S
  obtain ⟨x, hxS, hx⟩ := hS g ⟨hg, hgT, hfix⟩
  exact absurd (hfar x hxS) (not_le.2 hx)

/-- **No wound frame at the end, from its three parts** (item F33). A nonconstant integral class,
finitely many residues on orbits and reachable generic points give `NotWoundAtEnd`. -/
theorem notWoundAtEnd_of_split (h₁ : IntegralClassOfWound k p) (h₂ : FiniteOrbitResidues k p)
    (h₃ : ReachableGenericPoint k p) : NotWoundAtEnd k p :=
  notWoundAtEnd_of_genericOrbitClass h₂ (genericOrbitClass_of_split h₁ h₃)

end Model

end Singularity
