/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.GaussChoice
import Singularity.Link.MonomialValuation
import Singularity.Link.Skeleton

/-!
# The monomial points of the link

This file builds the monomial point `Φ_S(α)` of Section 7.5 of Volume 10 as a point of `X^beth` and of the link `L(X, π)`, at a point `x` of a scheme whose local ring has a regular system of parameters `z_i`.

By Theorem 7.2.3(2), the monomial seminorm `|·|_α` with weights `α ≥ 0` in the `z_i` is a multiplicative seminorm on `𝒪_{X,x}` bounded by `1` (`monomialRingSeminorm`). Restricted to the sections on an affine open set around `x`, it gives a point of `X^beth` (Proposition 7.1.5(4), `BethPoint.ofStalk`). Its centre is a generization of `x`, and its seminorm on `𝒪_{X,x}` is `|·|_α`, so it is the monomial point of Definition 7.2.1 (`BethPoint.isMonomialAt_monomialPoint`). If `π` is generated at `x` by the monomial `∏ z_i^{m_i}` and `∑ m_i α_i = 1`, then `|π| = e^{-1}`, so the point lies in the link (`LinkPoint.monomialPoint`). This is the existence part of the map `Φ_S` of Theorem 7.5.3(1), and the computation after Definition 7.5.1.

## Main definitions

* `Singularity.monomialRingSeminorm`: the monomial seminorm `|·|_α` as a multiplicative seminorm on the local ring.
* `Singularity.BethPoint.monomialPoint`: the monomial point of `X^beth` at `x`.
* `Singularity.LinkPoint.monomialPoint`: the monomial point of `L(X, π)` at `x`, for `∑ m_i α_i = 1`.

## Main results

* `Singularity.monomialNorm_prod_pow`: `|z^β|_α = e^{-⟨α, β⟩}`.
* `Singularity.BethPoint.seminorm_stalkSpecializes_ofStalk`: the seminorm of `ofStalk x η` on `𝒪_{X,x}` is `η`.
* `Singularity.BethPoint.isMonomialAt_monomialPoint`, `Singularity.BethPoint.idealNorm_monomialPoint`.
* `Singularity.LinkPoint.exists_isMonomialAt`: for a regular system of parameters `z` of `𝒪_{X,x}`, a field `k` in `𝒪_{X,x}`, weights `α ≥ 0` and `π_x = (∏ z_i^{m_i})` with `∑ m_i α_i = 1`, there is a point of the link that is the monomial point of `𝒪_{X,x}` with weights `α` in the `z_i`.
-/

open AlgebraicGeometry CategoryTheory IsLocalRing MvPowerSeries

universe u

namespace Singularity

section Ring

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] {ι : Type*} [Fintype ι]
  {z : ι → R} {α : ι → ℝ}

/-- The norm of a monomial: `|z^β|_α = e^{-⟨α, β⟩}`, since the expansion of `z^β` in `R̂ = κ̂[[z]]` is the monomial `X^β`. -/
theorem monomialNorm_prod_pow (hα : 0 ≤ α) (hexp : HasPowerSeriesExpansion z) (β : ι → ℕ) :
    monomialNorm z α (∏ i, z i ^ β i) = Real.exp (-exponentWeight α β) := by
  classical
  obtain ⟨φ, hφ⟩ := hexp
  set β' : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm β with hβ'
  have hcoe : (β' : ι → ℕ) = β := Finsupp.coe_equivFunOnFinite_symm β
  have hexpand : φ.symm (algebraMap R (AdicCompletion (maximalIdeal R) R) (∏ i, z i ^ β i)) =
      monomial β' 1 := by
    rw [← prod_X_pow_eq_monomial, map_prod, map_prod, hcoe]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_pow, map_pow, ← hφ, RingEquiv.symm_apply_apply]
  have hm : IsMinWeight α
      (φ.symm (algebraMap R (AdicCompletion (maximalIdeal R) R) (∏ i, z i ^ β i)))
      (exponentWeight α β) := by
    rw [hexpand]
    refine ⟨⟨β', by simp, by rw [hcoe]⟩, fun γ hγ => ?_⟩
    rw [coeff_monomial] at hγ
    split_ifs at hγ with h
    · rw [h, hcoe]
    · exact absurd rfl hγ
  exact monomialNorm_eq_exp (hm.nonneg hα) (mem_monomialIdeal_iff_le hα φ hφ hm)

variable (z α) in
/-- Theorem 7.2.3(2) of Volume 10: the monomial seminorm `|·|_α` is a multiplicative seminorm on
`R`. -/
noncomputable def monomialRingSeminorm (hα : 0 ≤ α) (hexp : HasPowerSeriesExpansion z) :
    MulRingSeminorm R where
  toFun := monomialNorm z α
  map_zero' := monomialNorm_zero z α
  add_le' f g := (monomialNorm_add_le_max_of_hasPowerSeriesExpansion hα hexp f g).trans
    (max_le_add_of_nonneg (monomialNorm_nonneg z α f) (monomialNorm_nonneg z α g))
  neg' := monomialNorm_neg z α
  map_one' := by
    have := isPrime_weightPrime hα hexp
    obtain ⟨φ, hφ⟩ := id hexp
    rw [← monomialNorm_algebraMap hα φ hφ, map_one, monomialNorm_one hα hexp]
  map_mul' := monomialNorm_mul_of_hasPowerSeriesExpansion hα hexp

theorem monomialRingSeminorm_apply (hα : 0 ≤ α) (hexp : HasPowerSeriesExpansion z) (f : R) :
    monomialRingSeminorm z α hα hexp f = monomialNorm z α f :=
  rfl

end Ring

namespace BethPoint

variable {X : Scheme.{u}}

/-- The seminorm of the point `ofSeminorm` of `f ↦ η(f_x)` on the sections over an affine open set `U` around `x`, read on `𝒪_{X,x}` through the specialization of its centre to `x`, is `η`. The local ring `𝒪_{X,x}` is a localization of `Γ(X, U)`, both seminorms agree on the germs of sections, and the germs of sections outside the prime of `x` are units, of value `1`. -/
theorem seminorm_stalkSpecializes_ofSeminorm {U : X.affineOpens} {x : X} (hx : x ∈ U.1)
    (η : MulRingSeminorm (X.presheaf.stalk x)) (hη : ∀ f, η f ≤ 1)
    (h : (ofSeminorm U.2 (comapSeminorm η (X.presheaf.germ U.1 x hx).hom)
      fun _ => hη _).centre ⤳ x) (f : X.presheaf.stalk x) :
    (ofSeminorm U.2 (comapSeminorm η (X.presheaf.germ U.1 x hx).hom) fun _ => hη _).seminorm
      ((X.presheaf.stalkSpecializes h).hom f) = η f := by
  set w := ofSeminorm U.2 (comapSeminorm η (X.presheaf.germ U.1 x hx).hom) fun _ => hη _
  have hc : w.centre ∈ U.1 := ofSeminorm_centre_mem U.2 _ _
  have hgerm : ∀ a : Γ(X, U.1),
      w.seminorm ((X.presheaf.stalkSpecializes h).hom (X.presheaf.germ U.1 x hx a)) =
        η (X.presheaf.germ U.1 x hx a) := by
    intro a
    rw [← CommRingCat.comp_apply, TopCat.Presheaf.germ_stalkSpecializes]
    exact ofSeminorm_germ U.2 _ _ hc a
  let := TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨x, hx⟩
  have := U.2.isLocalization_stalk ⟨x, hx⟩
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective
    (U.2.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl f
  have hspec := IsLocalization.mk'_spec (X.presheaf.stalk x) a s
  have hunit : IsUnit (algebraMap Γ(X, U.1) (X.presheaf.stalk x) (s : Γ(X, U.1))) :=
    IsLocalization.map_units _ s
  have hone : η (algebraMap Γ(X, U.1) (X.presheaf.stalk x) (s : Γ(X, U.1))) = 1 := by
    obtain ⟨u, hu⟩ := hunit
    have h1 := map_mul η (u : X.presheaf.stalk x) (↑u⁻¹ : X.presheaf.stalk x)
    rw [Units.mul_inv, map_one] at h1
    have h2 := hη (↑u⁻¹ : X.presheaf.stalk x)
    have h3 := hη (u : X.presheaf.stalk x)
    have h0 : 0 ≤ η (u : X.presheaf.stalk x) := apply_nonneg _ _
    rw [← hu]
    nlinarith
  have key := congrArg (fun g => w.seminorm ((X.presheaf.stalkSpecializes h).hom g)) hspec
  simp only [map_mul] at key
  have hs := hgerm s
  have ha := hgerm a
  change w.seminorm ((X.presheaf.stalkSpecializes h).hom
    (algebraMap Γ(X, U.1) (X.presheaf.stalk x) (s : Γ(X, U.1)))) =
      η (algebraMap Γ(X, U.1) (X.presheaf.stalk x) (s : Γ(X, U.1))) at hs
  change w.seminorm ((X.presheaf.stalkSpecializes h).hom
    (algebraMap Γ(X, U.1) (X.presheaf.stalk x) a)) =
      η (algebraMap Γ(X, U.1) (X.presheaf.stalk x) a) at ha
  rw [hs, hone, mul_one, ha, ← hspec, map_mul, hone, mul_one] at key
  exact key

/-- The seminorm of `ofStalk x η` on `𝒪_{X,x}`, through the specialization of its centre to `x`, is `η`. -/
theorem seminorm_stalkSpecializes_ofStalk (x : X) (η : MulRingSeminorm (X.presheaf.stalk x))
    (hη : ∀ f, η f ≤ 1) (h : (ofStalk x η hη).centre ⤳ x) (f : X.presheaf.stalk x) :
    (ofStalk x η hη).seminorm ((X.presheaf.stalkSpecializes h).hom f) = η f :=
  seminorm_stalkSpecializes_ofSeminorm (exists_affineOpens_mem x).choose_spec η hη h f

variable {ι : Type*} [Fintype ι]

/-- The monomial point of `X^beth` at `x` with weights `α ≥ 0` in the elements `z_i` of `𝒪_{X,x}` (Definition 7.2.1), for `z` with a power series expansion, for example a regular system of parameters (Theorem 7.2.3). -/
noncomputable def monomialPoint (x : X) [IsNoetherianRing (X.presheaf.stalk x)]
    {z : ι → X.presheaf.stalk x} {α : ι → ℝ} (hα : 0 ≤ α) (hexp : HasPowerSeriesExpansion z) :
    BethPoint X :=
  ofStalk x (monomialRingSeminorm z α hα hexp) (monomialNorm_le_one z α)

variable (x : X) [IsNoetherianRing (X.presheaf.stalk x)] {z : ι → X.presheaf.stalk x}
  {α : ι → ℝ} (hα : 0 ≤ α) (hexp : HasPowerSeriesExpansion z)

/-- The monomial point is the monomial point of `𝒪_{X,x}` with weights `α` in the `z_i`: its centre is a generization of `x`, and its seminorm on `𝒪_{X,x}` is `|·|_α`. -/
theorem isMonomialAt_monomialPoint : (monomialPoint x hα hexp).IsMonomialAt x z α :=
  ⟨centre_ofStalk_specializes x _ _, fun f =>
    seminorm_stalkSpecializes_ofStalk x _ (monomialNorm_le_one z α) _ f⟩

/-- The value of an ideal sheaf `J` at the monomial point is `|J_x|_α`. -/
theorem idealNorm_monomialPoint (J : X.IdealSheafData) :
    (monomialPoint x hα hexp).idealNorm J =
      seminormIdeal (monomialRingSeminorm z α hα hexp) (stalkIdeal J x) :=
  idealNorm_ofStalk x _ _ J

end BethPoint

namespace LinkPoint

variable {X : Scheme.{u}} {π : X.IdealSheafData} {ι : Type*} [Fintype ι]

/-- The monomial point of the link `L(X, π)` at `x` (Section 7.5): if `π_x` is generated by `∏ z_i^{m_i}` and `∑ m_i α_i = 1`, then `|π| = e^{-∑ m_i α_i} = e^{-1}` at the monomial point of `X^beth`. -/
noncomputable def monomialPoint (x : X) [IsNoetherianRing (X.presheaf.stalk x)]
    {z : ι → X.presheaf.stalk x} {α : ι → ℝ} (hα : 0 ≤ α) (hexp : HasPowerSeriesExpansion z)
    {m : ι → ℕ} (hπ : stalkIdeal π x = Ideal.span {∏ i, z i ^ m i})
    (hsum : exponentWeight α m = 1) : LinkPoint X π where
  toBethPoint := BethPoint.monomialPoint x hα hexp
  idealNorm_boundary := by
    rw [BethPoint.idealNorm_monomialPoint, hπ,
      seminormIdeal_span_singleton (monomialNorm_le_one z α), monomialRingSeminorm_apply,
      monomialNorm_prod_pow hα hexp, hsum]

theorem isMonomialAt_monomialPoint (x : X) [IsNoetherianRing (X.presheaf.stalk x)]
    {z : ι → X.presheaf.stalk x} {α : ι → ℝ} (hα : 0 ≤ α) (hexp : HasPowerSeriesExpansion z)
    {m : ι → ℕ} (hπ : stalkIdeal π x = Ideal.span {∏ i, z i ^ m i})
    (hsum : exponentWeight α m = 1) :
    (monomialPoint x hα hexp hπ hsum).IsMonomialAt x z α :=
  BethPoint.isMonomialAt_monomialPoint x hα hexp

/-- Theorem 7.5.3(1), existence of `Φ_S(α)`: let `z` be a regular system of parameters of the local ring of `X` at `x`, which contains a field `k`, let `π_x` be generated by `∏ z_i^{m_i}`, and let `α ≥ 0` with `∑ m_i α_i = 1`. Then some point of the link `L(X, π)` is the monomial point of `𝒪_{X,x}` with weights `α` in the `z_i`. -/
theorem exists_isMonomialAt (x : X) [IsRegularLocalRing (X.presheaf.stalk x)] {k : Type*}
    [Field k] [Algebra k (X.presheaf.stalk x)] {z : ι → X.presheaf.stalk x}
    (hz : Ideal.span (Set.range z) = maximalIdeal (X.presheaf.stalk x))
    (hd : ringKrullDim (X.presheaf.stalk x) = Fintype.card ι) {α : ι → ℝ} (hα : 0 ≤ α)
    {m : ι → ℕ} (hπ : stalkIdeal π x = Ideal.span {∏ i, z i ^ m i})
    (hsum : ∑ i, (m i : ℝ) * α i = 1) : ∃ u : LinkPoint X π, u.IsMonomialAt x z α :=
  have hexp := exists_hasPowerSeriesExpansion (k := k) hz hd
  ⟨monomialPoint x hα hexp hπ (by
    rw [exponentWeight, ← hsum]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _),
    isMonomialAt_monomialPoint x hα hexp hπ _⟩

end LinkPoint

end Singularity
