/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.MvPolynomial.Basic
import Singularity.Frames.FlowDomain
import Singularity.Statements.LinkCodim

/-!
# The chain conditions on a link frame

This file defines the class of link frames on which the proof of the restated Statement P (`FramePatchingCodimOver`, route change on issue #1432) runs, and proves the two facts about it that the triple induction needs at the start: the trivial frames are in the class, and every frame of the class has codimension at most `trdeg_k K` at every point of its link.

## Main definitions

* `LinkFrame.IsGroupLawCoaction θ c`: the flow `θ` is a coaction of the formal group law `X + Y + c X Y`.
* `LinkFrame.IsRegularRatAt z c`: the rational function `c` is regular at `z`.
* `LinkFrame.IsScaledIntegralAt A θ N x`, `LinkFrame.IsScaledIntegral A θ N`: the flow `θ` is integral after scaling by `π^N` at the point `x`, and at every point.
* `LinkFrame.IsIntegralFlow A i N`: the flow `θ_i` is integral after scaling by `π^N` on its domain, with radius `Λ_i = e^(-N)`.
* `LinkFrame.ChainConditions A`: the frame `A` has a torus expansion, every flow of its chain is a coaction of a formal group law `X + Y + c X Y` with `c` regular at every point, and every flow is integral for some `N`.

## Main results

* `LinkFrame.isTorusExpansion_C`: for a frame of torus rank `0` the constant map is the torus expansion.
* `LinkFrame.isGaussOne_C`: a germ of norm `1` at the centre of `w` has Gauss norm `1` at `w`.
* `LinkFrame.codimLE_trdeg`: a frame with a torus expansion has codimension at most `trdeg_k K` at every point of its link.
* `LinkFrame.IsScaledIntegral.mono`: integrality after scaling by `π^N` passes to every `N' ≥ N`.
* `LinkFrame.IsIntegralFlow.chainAt`: the chain read at `x` is integral after scaling at `x`.
* `LinkFrame.chainConditions_of_isTrivial`: the trivial frames satisfy the chain conditions.
* `LinkFrame.ChainConditions.exists_codimLE`: every frame with the chain conditions has a codimension bound.

## The choices

The chain of a `LinkFrame` is a list of ring maps `θ_i : K → K⟦T⟧` with no group law (see `Singularity/Statements/Frame.lean`). The argument for Statement P uses chains of coactions of formal group laws, as they come from ball families of a given radius: the translation `y ↦ y + T X` is a coaction of the additive law `X + Y`, and `e ↦ e (1 + T X)` in log coordinates is a coaction of the law `X + Y + T X Y`. The coaction is stated coefficientwise, as a finite sum: `θ_a(θ_b(f)) = ∑_m θ_m(f) [S^a T^b] (S + T + c S T)^m`. The constant `c` is asked to be zero or regular at every point, and zero is regular. A boundary monomial would be too strong: the constant `T` of a log translation is a coordinate of the chart, which need not be a boundary monomial. The codimension bound below needs none of these conditions.

The integrality field is the fallback of item PC.4s.1 on issue #1432. For every flow `θ_i` there is `N_i` with `Λ_i = e^(-N_i)` such that, at every point `x` and for a generator `a` of `π` at `x`, the series `∑_m a^(N_i m) θ_{i,m}(f) T^m` has coefficients in `𝒪_{X,x}` for every germ `f` at `x`. Since `|π|_w = e^(-1)` on the link, this is condition (C2) in algebraic form. It is stated for every generator `a`, as two generators differ by a unit. It passes to a larger `N_i` (`LinkFrame.IsScaledIntegral.mono`), with the radius lowered to `e^(-N_i)` (`LinkFrame.ChainConditions.withRadius`), which is how frames with other radii are brought into the class.

The class may gain more conditions when the proofs of P5 to P8 need them (items PC.3 and PC.9 on issue #1432), as long as the trivial frames keep them and the constructions of the triple induction preserve them.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry

universe u

namespace Singularity

namespace LinkFrame

/-- The ring map `θ : K → K⟦T⟧` is a coaction of the formal group law `X + Y + c X Y`: for every `f` and all `a, b`, the coefficient `θ_a(θ_b(f))` is `∑_m θ_m(f)` times the coefficient of `S^a T^b` in `(S + T + c S T)^m`. Only `m ≤ a + b` contribute. -/
def IsGroupLawCoaction {K : Type*} [CommRing K] (θ : K →+* PowerSeries K) (c : K) : Prop :=
  ∀ f (a b : ℕ), PowerSeries.coeff a (θ (PowerSeries.coeff b (θ f))) =
    ∑ m ∈ Finset.range (a + b + 1), PowerSeries.coeff m (θ f) *
      ((MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.C c * MvPolynomial.X 0 *
          MvPolynomial.X 1 : MvPolynomial (Fin 2) K) ^ m).coeff
        (Finsupp.single 0 a + Finsupp.single 1 b)

variable {k : Type u} [Field k] (A : LinkFrame.{u} k)

/-- The rational function `c` is regular at `z`: it is the image of a germ at `z`. -/
def IsRegularRatAt (z : A.X) (c : A.X.functionField) : Prop :=
  ∃ a : A.X.presheaf.stalk z, algebraMap _ _ a = c

/-- The rational function `0` is regular at every point. -/
theorem isRegularRatAt_zero (z : A.X) : A.IsRegularRatAt z 0 :=
  ⟨0, map_zero _⟩

/-- The ring map `θ : K → K⟦T⟧` is integral after scaling by `π^N` at the point `x`: for every generator `a` of the boundary `π` at `x`, every germ `f` at `x` and every `m`, the rational function `a^(N m) θ_m(f)` is regular at `x`. So the series `∑_m a^(N m) θ_m(f) T^m` has coefficients in `𝒪_{X,x}`. -/
def IsScaledIntegralAt (θ : A.X.functionField →+* PowerSeries A.X.functionField) (N : ℕ)
    (x : A.X) : Prop :=
  ∀ a : A.X.presheaf.stalk x, stalkIdeal A.boundary x = Ideal.span {a} →
    ∀ (f : A.X.presheaf.stalk x) (m : ℕ), A.IsRegularRatAt x
      (algebraMap _ A.X.functionField a ^ (N * m) *
        PowerSeries.coeff m (θ (algebraMap _ A.X.functionField f)))

/-- The ring map `θ : K → K⟦T⟧` is integral after scaling by `π^N`: it is so at every point (`IsScaledIntegralAt`). -/
def IsScaledIntegral (θ : A.X.functionField →+* PowerSeries A.X.functionField) (N : ℕ) : Prop :=
  ∀ x : A.X, A.IsScaledIntegralAt θ N x

/-- The flow `θ_i` of the chain is integral of level `N`: its radius is `Λ_i = e^(-N)`, and it is integral after scaling by `π^N` at every point of its domain (`IsScaledIntegralAt`). -/
def IsIntegralFlow (i : Fin A.chainLength) (N : ℕ) : Prop :=
  A.radius i = Real.exp (-(N : ℝ)) ∧
    ∀ x, InDom A.flowDomain i x → A.IsScaledIntegralAt (A.flow i) N x

/-- Integrality at `x` after scaling by `π^N` passes to every `N' ≥ N`: `a^(N' m) θ_m(f) = a^((N' - N) m) a^(N m) θ_m(f)`. -/
theorem IsScaledIntegralAt.mono {A : LinkFrame.{u} k}
    {θ : A.X.functionField →+* PowerSeries A.X.functionField} {N N' : ℕ} {x : A.X}
    (h : A.IsScaledIntegralAt θ N x) (hN : N ≤ N') : A.IsScaledIntegralAt θ N' x := by
  intro a ha f m
  obtain ⟨r, hr⟩ := h a ha f m
  refine ⟨a ^ ((N' - N) * m) * r, ?_⟩
  rw [map_mul, map_pow, hr, ← mul_assoc, ← pow_add, ← add_mul, Nat.sub_add_cancel hN]

/-- Integrality after scaling by `π^N` passes to every `N' ≥ N` (`IsScaledIntegralAt.mono`). -/
theorem IsScaledIntegral.mono {A : LinkFrame.{u} k}
    {θ : A.X.functionField →+* PowerSeries A.X.functionField} {N N' : ℕ}
    (h : A.IsScaledIntegral θ N) (hN : N ≤ N') : A.IsScaledIntegral θ N' :=
  fun x => (h x).mono hN

/-- The chain read at `x` is integral at `x` after scaling by `π^N` when the flow `θ_i` is integral of level `N`: on the domain of `θ_i` it is `θ_i`, and off the domain it is the constant embedding, whose coefficients are `f` and `0`. -/
theorem IsIntegralFlow.chainAt {A : LinkFrame.{u} k} {i : Fin A.chainLength} {N : ℕ}
    (hN : A.IsIntegralFlow i N) (x : A.X) : A.IsScaledIntegralAt (A.chainAt x i) N x := by
  by_cases h : InDom A.flowDomain i x
  · rw [chainAt_apply_of_inDom h]
    exact hN.2 x h
  · rw [chainAt_apply_of_not_inDom h]
    intro a _ f m
    rcases m with _ | m
    · exact ⟨f, by simp⟩
    · simpa [PowerSeries.coeff_C] using A.isRegularRatAt_zero x

/-- The chain conditions on the frame `A`, the class of the restated Statement P: `A` has a torus expansion (`IsTorusExpansion`), every flow `θ_i` of its chain is a coaction of a formal group law `X + Y + c_i X Y` (`IsGroupLawCoaction`) where `c_i` is regular at every point of `X`, for instance zero, and every flow `θ_i` is integral of some level `N_i` (`IsIntegralFlow`): `Λ_i = e^(-N_i)`, and `θ_i` is integral after scaling by `π^(N_i)`. -/
structure ChainConditions : Prop where
  exists_torusExpansion : ∃ τ, A.IsTorusExpansion τ
  groupLaw : ∀ i, ∃ c : A.X.functionField,
    (∀ z, A.IsRegularRatAt z c) ∧ IsGroupLawCoaction (A.flow i) c
  integral : ∀ i, ∃ N : ℕ, A.IsIntegralFlow i N

/-- For a frame of torus rank `0` the constant map `f ↦ f` is the torus expansion. -/
theorem isTorusExpansion_C (h : A.rank = 0) : A.IsTorusExpansion MvPowerSeries.C := by
  have : IsEmpty (Fin A.rank) := by rw [h]; infer_instance
  intro ℓ f _
  simp [Finset.univ_eq_empty]

/-- A germ `a` of norm `1` at the centre of `w` has Gauss norm `1` at `w`: the constant power series `a` has `GaussLE` at most `1`, and not at most any `c < 1`. -/
theorem isGaussOne_C (w : A.Link) (a : A.X.presheaf.stalk w.centre) (ha : w.seminorm a = 1) :
    A.IsGaussOne w (MvPowerSeries.C (algebraMap _ A.X.functionField a)) := by
  have hzero : ∀ c : ℝ, c / ∏ i, A.radius i ^
      (Finsupp.sumFinsuppEquivProdFinsupp (0 : Fin A.rank ⊕ Fin A.chainLength →₀ ℕ)).2 i = c := by
    intro c
    simp
  simp only [IsGaussOne, GaussLE, BethPoint.NormLE]
  refine ⟨fun d => ?_, fun c hc h => ?_⟩
  · by_cases hd : d = 0
    · subst hd
      rw [MvPowerSeries.coeff_zero_C, hzero]
      exact ⟨a, 1, by rw [map_one]; exact one_pos, by rw [map_one, mul_one], by
        rw [map_one, mul_one]; exact w.le_one a⟩
    · rw [MvPowerSeries.coeff_C]
      simp only [hd, ↓reduceIte]
      have hpos : 0 < 1 / ∏ i, A.radius i ^ (Finsupp.sumFinsuppEquivProdFinsupp d).2 i :=
        one_div_pos.mpr (Finset.prod_pos fun i _ => pow_pos (A.radius_pos i) _)
      exact ⟨0, 1, by rw [map_one]; exact one_pos, by rw [zero_mul, map_zero], by
        rw [map_zero, map_one, mul_one]; exact hpos.le⟩
  · obtain ⟨a', b', hb, heq, hle⟩ := h 0
    rw [MvPowerSeries.coeff_zero_C, ← map_mul] at heq
    rw [hzero] at hle
    have hab : a * b' = a' := IsFractionRing.injective _ A.X.functionField heq
    rw [← hab, map_mul, ha] at hle
    exact absurd (le_of_mul_le_mul_right hle hb) (not_le.mpr hc)

/-- A frame with a torus expansion `τ` has codimension at most `trdeg_k K` at every point of its link: at the centre `z`, take no witnesses (`ρ = 0`) and a generator of `π` at `z`. A polynomial in no variables with a unit coefficient is that unit, so the independence condition holds. -/
theorem codimLE_trdeg {τ : A.X.functionField →+* MvPowerSeries (Fin A.rank) A.X.functionField}
    (hτ : A.IsTorusExpansion τ) :
    A.CodimLE (letI := A.algebraFunctionField; (Algebra.trdeg k A.X.functionField).toNat) := by
  intro w
  obtain ⟨a, -, ha⟩ := A.boundary_invertible w.centre
  refine ⟨τ, a, 0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, hτ, ha,
    (Nat.zero_add _).ge, fun i => i.elim0, fun i => i.elim0, ?_⟩
  intro D q hq _
  obtain ⟨α, hα⟩ := hq
  have hs : q.support = {α} := by
    ext β
    rw [Subsingleton.elim β α, Finset.mem_singleton, MvPolynomial.mem_support_iff]
    exact iff_of_true hα.ne_zero rfl
  refine ⟨0, q.coeff α, hα, ?_⟩
  rw [hs, Finset.sum_singleton, Finset.univ_eq_empty, Finset.prod_empty, mul_one,
    MvPowerSeries.coeff_zero_C]

/-- The trivial frames satisfy the chain conditions: the torus expansion is the constant map, and the chain is empty. -/
theorem chainConditions_of_isTrivial (h : A.IsTrivial) : A.ChainConditions := by
  have : IsEmpty (Fin A.chainLength) := by rw [h.2]; infer_instance
  exact ⟨⟨_, A.isTorusExpansion_C h.1⟩, isEmptyElim, isEmptyElim⟩

/-- Every frame with the chain conditions has codimension at most some `m` at every point of its link, namely `m = trdeg_k K` (`codimLE_trdeg`). -/
theorem ChainConditions.exists_codimLE {A : LinkFrame.{u} k} (h : A.ChainConditions) :
    ∃ m, A.CodimLE m := by
  obtain ⟨τ, hτ⟩ := h.exists_torusExpansion
  exact ⟨_, A.codimLE_trdeg hτ⟩

end LinkFrame

end Singularity
