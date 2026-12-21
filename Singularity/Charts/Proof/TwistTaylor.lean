/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.TaylorMap
import Singularity.Charts.Proof.StableTorus
import Singularity.Charts.GaussEmbedding

/-!
# Twisted Taylor maps

Let `x = (x_i)_{i ∈ ι}` be a tuple in `Ω` that is algebraically independent over a subfield `K`.
For power series `σ_i` without constant term, the substitution `x_i ↦ x_i (1 + σ_i)` over `K`
is a ring map from `K(x)` into a ring of power series over `Ω`. With `σ_i = Y_i` it sends `c(x)`,
for a polynomial `c` over `K`, to `c(x (1 + Y))`, whose coefficients are those that condition
(BL) of `Charts.HasTwistBL` reads. This is the multiplicative, several variable analogue of the
Taylor maps of `Charts.Proof.TaylorMap`.

## Main results

* `Charts.IsTwistTaylor`: a ring map `τ` on a field `F` with `τ(c) = c` on `L` and
  `τ(x_i) = x_i (1 + σ_i)`.
* `Charts.exists_isTwistTaylor`: such a map exists on `K(x)` when `x` is algebraically
  independent over `K`, and its constant term is the identity.
* `Charts.IsTwistTaylor.apply_eval`: `τ(c(x))` is `c` evaluated at `x (1 + σ)`, for every
  polynomial `c` with coefficients in `L`.
* `Charts.IsTwistTaylor.apply_eval_eq_expandAt`: for `σ = Y` this is `c(x (1 + Y))`
  (`Charts.expandAt`), read as a power series.

## The proofs

`K(x)` is the fraction field of `K[x]`, which is the polynomial ring by independence
(`AlgebraicIndependent.aevalEquivField`). The map `P ↦ P(x (1 + σ))` on `K[X]` has constant term
`P(x)`, which is non-zero for `P ≠ 0`, so it sends non-zero polynomials to units and extends to
fractions. The constant term of the extension agrees with the inclusion on `K` and on every
`x_i`, so it is the inclusion (`Charts.adjoinTuple_ringHom_ext`). For the evaluation formula,
a polynomial with coefficients in `L` comes from a polynomial over `L`, and two ring maps out of
a polynomial ring that agree on constants and variables are equal.
-/

open NNReal

universe u

namespace Singularity.Charts

noncomputable section

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

/-- A twisted Taylor map along `x` over `L` with twists `σ`, on a field `F`: a ring map
`τ : F → Ω⟦Y⟧` with `τ(c) = c` for `c ∈ L ∩ F` and `τ(x_i) = x_i (1 + σ_i)` when `x_i ∈ F`. -/
def IsTwistTaylor (L : IntermediateField k (HahnSeries ℝ κ)) {ι υ : Type*}
    (x : ι → HahnSeries ℝ κ) (σ : ι → MvPowerSeries υ (HahnSeries ℝ κ))
    {F : IntermediateField k (HahnSeries ℝ κ)} (τ : F →+* MvPowerSeries υ (HahnSeries ℝ κ)) :
    Prop :=
  (∀ c (hc : c ∈ F), c ∈ L → τ ⟨c, hc⟩ = MvPowerSeries.C c) ∧
    ∀ i (hx : x i ∈ F), τ ⟨x i, hx⟩ = MvPowerSeries.C (x i) * (1 + σ i)

/-- **Existence.** If `x` is algebraically independent over `K` and every `σ_i` has no constant
term, there is a twisted Taylor map along `x` over `K` with twists `σ` on `K(x)`, and its
constant term is the identity. -/
theorem exists_isTwistTaylor {K : IntermediateField k (HahnSeries ℝ κ)} {ι υ : Type*}
    {x : ι → HahnSeries ℝ κ} (hx : AlgebraicIndependent K x)
    (σ : ι → MvPowerSeries υ (HahnSeries ℝ κ))
    (hσ : ∀ i, MvPowerSeries.constantCoeff (σ i) = 0) :
    ∃ τ : adjoinTuple K x →+* MvPowerSeries υ (HahnSeries ℝ κ), IsTwistTaylor K x σ τ ∧
      ∀ f, MvPowerSeries.constantCoeff (τ f) = (f : Ω) := by
  set φ : MvPolynomial ι K →+* MvPowerSeries υ Ω :=
    MvPolynomial.eval₂Hom (MvPowerSeries.C.comp (algebraMap K Ω))
      fun i => MvPowerSeries.C (x i) * (1 + σ i) with hφ
  have hcc : ∀ P, MvPowerSeries.constantCoeff (φ P) = MvPolynomial.aeval x P := by
    intro P
    have h1 : (MvPowerSeries.constantCoeff (σ := υ) (R := Ω)).comp
        ((MvPowerSeries.C (σ := υ) (R := Ω)).comp (algebraMap K Ω)) = algebraMap K Ω :=
      RingHom.ext fun f => by simp
    have h2 : (fun i => MvPowerSeries.constantCoeff (MvPowerSeries.C (x i) * (1 + σ i))) = x :=
      funext fun i => by simp [hσ]
    rw [hφ, MvPolynomial.coe_eval₂Hom, MvPolynomial.hom_eval₂, h1, h2, MvPolynomial.aeval_def]
  have hu : ∀ P : nonZeroDivisors (MvPolynomial ι K), IsUnit (φ P) := fun P => by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, hcc]
    exact Ne.isUnit fun h0 => nonZeroDivisors.ne_zero P.2 (algebraicIndependent_iff.1 hx _ h0)
  set Fa := IntermediateField.adjoin K (Set.range x)
  have hle : adjoinTuple K x ≤ Fa.restrictScalars k := by
    rw [adjoinTuple, ← IntermediateField.restrictScalars_adjoin]
  let e : adjoinTuple K x →+* Fa :=
    { toFun := fun y => ⟨y.1, hle y.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let τ : adjoinTuple K x →+* MvPowerSeries υ Ω :=
    ((IsLocalization.lift (S := FractionRing (MvPolynomial ι K)) hu).comp
      (hx.reprField : Fa →+* FractionRing (MvPolynomial ι K))).comp e
  have hτg : ∀ (P : MvPolynomial ι K) {y : Ω} (hy : y ∈ adjoinTuple K x),
      MvPolynomial.aeval x P = y → τ ⟨y, hy⟩ = φ P := by
    rintro P _ hy rfl
    have h1 : e ⟨MvPolynomial.aeval x P, hy⟩ =
        hx.aevalEquivField (algebraMap _ (FractionRing (MvPolynomial ι K)) P) :=
      Subtype.ext (by rw [AlgebraicIndependent.aevalEquivField_algebraMap_apply_coe]; rfl)
    have h2 : hx.reprField (hx.aevalEquivField
        (algebraMap _ (FractionRing (MvPolynomial ι K)) P)) =
        algebraMap _ (FractionRing (MvPolynomial ι K)) P :=
      hx.aevalEquivField.symm_apply_apply _
    show IsLocalization.lift hu (hx.reprField (e ⟨_, hy⟩)) = φ P
    rw [h1, h2, IsLocalization.lift_eq]
  have hτ : IsTwistTaylor K x σ τ := by
    refine ⟨fun c hc hcK => ?_, fun i hxi => ?_⟩
    · rw [hτg (MvPolynomial.C ⟨c, hcK⟩) hc (by simp)]
      simp [φ]
    · rw [hτg (MvPolynomial.X i) hxi (MvPolynomial.aeval_X x i)]
      simp [φ]
  refine ⟨τ, hτ, fun f => ?_⟩
  have key : MvPowerSeries.constantCoeff.comp τ = (adjoinTuple K x).val.toRingHom :=
    adjoinTuple_ringHom_ext
      (fun c hc => by
        change MvPowerSeries.constantCoeff (τ ⟨c, _⟩) = c
        rw [hτ.1 c _ hc, MvPowerSeries.constantCoeff_C])
      (fun j => by
        change MvPowerSeries.constantCoeff (τ ⟨x j, _⟩) = x j
        rw [hτ.2 j, map_mul, MvPowerSeries.constantCoeff_C, map_add, map_one, hσ, add_zero,
          mul_one])
  exact DFunLike.congr_fun key f

/-- **Evaluation.** A twisted Taylor map sends `c(x)`, for a polynomial `c` with coefficients in
`L`, to `c` evaluated at `x (1 + σ)`. -/
theorem IsTwistTaylor.apply_eval {L F : IntermediateField k (HahnSeries ℝ κ)} {ι υ : Type*}
    {x : ι → HahnSeries ℝ κ} {σ : ι → MvPowerSeries υ (HahnSeries ℝ κ)}
    {τ : F →+* MvPowerSeries υ (HahnSeries ℝ κ)} (hτ : IsTwistTaylor L x σ τ) (hLF : L ≤ F)
    (hxF : ∀ i, x i ∈ F) {c : MvPolynomial ι (HahnSeries ℝ κ)} (hc : ∀ n, c.coeff n ∈ L)
    (h : MvPolynomial.eval x c ∈ F) :
    τ ⟨MvPolynomial.eval x c, h⟩ =
      MvPolynomial.eval₂ MvPowerSeries.C (fun i => MvPowerSeries.C (x i) * (1 + σ i)) c := by
  obtain ⟨g, rfl⟩ : c ∈ Set.range (MvPolynomial.map (algebraMap L Ω)) :=
    MvPolynomial.mem_range_map_iff_coeffs_subset.2 fun y hy => by
      obtain ⟨n, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hy
      exact ⟨⟨_, hc n⟩, rfl⟩
  let ψ : MvPolynomial ι L →+* F :=
    MvPolynomial.eval₂Hom (IntermediateField.inclusion hLF).toRingHom fun i => ⟨x i, hxF i⟩
  have hψ : (F.val.toRingHom).comp ψ = MvPolynomial.eval₂Hom (algebraMap L Ω) x :=
    MvPolynomial.ringHom_ext (fun a => by simp [ψ]) fun i => by simp [ψ]
  have hτψ : τ.comp ψ = MvPolynomial.eval₂Hom (MvPowerSeries.C.comp (algebraMap L Ω))
      fun i => MvPowerSeries.C (x i) * (1 + σ i) :=
    MvPolynomial.ringHom_ext
      (fun a => by
        simp only [ψ, RingHom.comp_apply, MvPolynomial.eval₂Hom_C]
        exact hτ.1 a (hLF a.2) a.2)
      fun i => by
        simp only [ψ, RingHom.comp_apply, MvPolynomial.eval₂Hom_X']
        exact hτ.2 i (hxF i)
  have e1 : (⟨MvPolynomial.eval x (MvPolynomial.map (algebraMap L Ω) g), h⟩ : F) = ψ g := by
    refine Subtype.ext ?_
    show MvPolynomial.eval x (MvPolynomial.map (algebraMap L Ω) g) = (ψ g : Ω)
    rw [MvPolynomial.eval_map]
    exact (DFunLike.congr_fun hψ g).symm
  rw [e1, ← RingHom.comp_apply, hτψ, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_map]

/-- Evaluating at `x (1 + Y)` is `c(x (1 + Y))` (`Charts.expandAt`), read as a power series. -/
theorem eval₂_C_eq_expandAt {ι : Type*} (x : ι → HahnSeries ℝ κ)
    (c : MvPolynomial ι (HahnSeries ℝ κ)) :
    MvPolynomial.eval₂ MvPowerSeries.C
      (fun i => MvPowerSeries.C (x i) * (1 + MvPowerSeries.X i)) c =
      (expandAt x c : MvPowerSeries ι (HahnSeries ℝ κ)) := by
  have key : (MvPolynomial.eval₂Hom MvPowerSeries.C
      fun i => MvPowerSeries.C (x i) * (1 + MvPowerSeries.X i)) =
      MvPolynomial.coeToMvPowerSeries.ringHom.comp
        (MvPolynomial.bind₁ fun i => MvPolynomial.C (x i) * (1 + MvPolynomial.X i)).toRingHom :=
    MvPolynomial.ringHom_ext (fun a => by simp) fun i => by simp
  exact DFunLike.congr_fun key c

/-- **Evaluation, `σ = Y`.** A twisted Taylor map with twists `Y` sends `c(x)`, for `c` with
coefficients in `L`, to `c(x (1 + Y))`. -/
theorem IsTwistTaylor.apply_eval_eq_expandAt {L F : IntermediateField k (HahnSeries ℝ κ)}
    {ι : Type*} {x : ι → HahnSeries ℝ κ} {τ : F →+* MvPowerSeries ι (HahnSeries ℝ κ)}
    (hτ : IsTwistTaylor L x MvPowerSeries.X τ) (hLF : L ≤ F) (hxF : ∀ i, x i ∈ F)
    {c : MvPolynomial ι (HahnSeries ℝ κ)} (hc : ∀ n, c.coeff n ∈ L)
    (h : MvPolynomial.eval x c ∈ F) :
    τ ⟨MvPolynomial.eval x c, h⟩ = (expandAt x c : MvPowerSeries ι (HahnSeries ℝ κ)) :=
  (hτ.apply_eval hLF hxF hc h).trans (eval₂_C_eq_expandAt x c)

end

end Singularity.Charts
