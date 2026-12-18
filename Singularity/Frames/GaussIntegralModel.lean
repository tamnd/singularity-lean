/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.ChainConditions
import Singularity.Frames.GaussEmbedding
import Singularity.Monomialization.Chart.StatementM
import Singularity.Statements.StableChartFlat

/-!
# Integral models of the transported flows

This file continues item PC.8 of the route change for Statement P (issue #1432): P8, charts near the level fibre. Let `w` be a valuative point of the link of a frame `A`, with centre `x`, and let `σ : K → Ω` be an isometric `k`-embedding of the function field for `|·|_w`.

## The model

An affine open `U ∋ x` gives the affine model `B = Γ(U, 𝒪)` of `K/k`, with `|b|_w ≤ 1` on `B`. The quotients `a / s` with `a, s ∈ B` and `|s|_w = 1` are exactly the local ring `𝒪_{X,x}`: such an `s` is a unit at `x`, since the elements of the maximal ideal have `|s|_w < 1`. So the local ring of the affine model `σ(B)` of `σ(K)` is `σ(𝒪_{X,x})`.

## Integral models

If the flow `θ_i` is integral after scaling by `π^N`, take a generator `h` of the boundary at `x` and `d = σ(h)^N`. Then `d^e θ_{i,e}(f) = σ(h^(N e) θ_{i,e}(f))` lies in `σ(𝒪_{X,x})` for every `f ∈ 𝒪_{X,x}`, which is hypothesis (H5♭) of Statement C♭ for the transported flow.

## Main results

* `LinkFrame.exists_isAffineModel_localRing`: an affine model of `K` whose local ring at the centre of `w` is `𝒪_{X,x}`.
* `LinkFrame.exists_hasIntegralModel_transportFlowAlgHom`: an affine model of `σ(K)` over which every scaled integral flow, moved to `σ(K)`, has an integral model.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry PowerSeries NNReal

universe u

namespace Singularity

namespace LinkFrame

variable {k : Type u} [Field k] (A : LinkFrame.{u} k)

attribute [local instance] LinkFrame.algebraFunctionField

/-- **The affine model at the centre.** For a valuative point `w` with centre `x` there is an affine model `B` of `K/k` with `|b|_w ≤ 1` on `B`, whose quotients `a / s` with `|s|_w = 1` are the elements of the local ring `𝒪_{X,x}`. -/
theorem exists_isAffineModel_localRing (w : A.Link) (hw : w.IsValuative) :
    ∃ B : Subalgebra k A.X.functionField, IsAffineModel B ∧
      (∀ b ∈ B, w.functionFieldValuation hw b ≤ 1) ∧
      ∀ z, (∃ a ∈ B, ∃ s ∈ B, w.functionFieldValuation hw s = 1 ∧ z = a / s) ↔
        ∃ o : A.X.presheaf.stalk w.centre, algebraMap _ A.X.functionField o = z := by
  have : LocallyOfFiniteType A.toBase := IsVariety.finiteType
  set K := A.X.functionField
  set x := w.centre
  set v := w.functionFieldValuation hw
  obtain ⟨U, hU⟩ : ∃ U : A.X.affineOpens, x ∈ U.1 := ⟨A.stableOpen x, A.mem_stableOpen x⟩
  have : Nonempty U.1 := ⟨⟨x, hU⟩⟩
  have hle : U.1 ≤ A.toBase ⁻¹ᵁ ⊤ := fun _ _ => trivial
  let φU : k →+* Γ(A.X, U.1) :=
    (A.toBase.appLE ⊤ U.1 hle).hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom
  have hφU : φU.FiniteType := by
    refine RingHom.FiniteType.comp (HasRingHomProperty.appLE (P := @LocallyOfFiniteType) A.toBase
      ‹_› ⟨⊤, isAffineOpen_top _⟩ U hle) ?_
    exact RingHom.FiniteType.of_surjective _ fun y => ⟨(Scheme.ΓSpecIso (.of k)).hom y, by simp⟩
  let : Algebra k Γ(A.X, U.1) := φU.toAlgebra
  have : Algebra.FiniteType k Γ(A.X, U.1) := hφU
  let σ : Γ(A.X, U.1) →ₐ[k] K :=
    { sectionsToFunctionField U.1 x hU with
      commutes' := fun c => by
        change algebraMap _ K (A.X.presheaf.germ U.1 x hU (φU c)) = _
        rw [show φU c = A.toBase.appLE ⊤ U.1 hle ((Scheme.ΓSpecIso (.of k)).inv c) from rfl,
          germ_appLE_top]
        exact A.algebraMap_germ_appTop x c }
  have hσ : ∀ t, σ t = algebraMap _ K (A.X.presheaf.germ U.1 x hU t) := fun _ => rfl
  have hσΓ : ∀ t, σ t = algebraMap Γ(A.X, U.1) K t := sectionsToFunctionField_apply U.1 x hU
  let : Algebra Γ(A.X, U.1) (A.X.presheaf.stalk x) := (A.X.presheaf.germ U.1 x hU).hom.toAlgebra
  have : IsLocalization.AtPrime (A.X.presheaf.stalk x) (U.2.primeIdealOf ⟨x, hU⟩).asIdeal :=
    U.2.isLocalization_stalk ⟨x, hU⟩
  refine ⟨σ.range, ⟨?_, ?_⟩, ?_, fun z => ⟨?_, ?_⟩⟩
  · rw [← Algebra.map_top]
    exact Subalgebra.FG.map σ Algebra.FiniteType.out
  · have := functionField_isFractionRing_of_isAffineOpen A.X U.1 U.2
    have : FaithfulSMul σ.range K :=
      (faithfulSMul_iff_algebraMap_injective _ _).2 Subtype.val_injective
    refine IsFractionRing.of_field σ.range K fun z => ?_
    obtain ⟨a, s, -, rfl⟩ := IsFractionRing.div_surjective (A := Γ(A.X, U.1)) z
    exact ⟨⟨σ a, σ.mem_range_self a⟩, ⟨σ s, σ.mem_range_self s⟩, by
      rw [← hσΓ, ← hσΓ]; rfl⟩
  · rintro _ ⟨t, rfl⟩
    exact w.functionFieldValuation_le_one hw _
  · rintro ⟨_, ⟨a, rfl⟩, _, ⟨s, rfl⟩, hs, rfl⟩
    have hsu : IsUnit (A.X.presheaf.germ U.1 x hU s) := by
      by_contra hn
      have := w.functionFieldValuation_lt_one hw ((IsLocalRing.mem_maximalIdeal _).2 hn)
      exact absurd hs this.ne
    have hs0 : σ s ≠ 0 := fun h0 => by
      change v (σ s) = 1 at hs
      rw [h0, map_zero] at hs
      exact zero_ne_one hs
    refine ⟨A.X.presheaf.germ U.1 x hU a * ↑hsu.unit⁻¹, ?_⟩
    change _ = σ a / σ s
    rw [eq_div_iff hs0, hσ, hσ, ← map_mul, mul_assoc, IsUnit.val_inv_mul, mul_one]
  · rintro ⟨o, rfl⟩
    obtain ⟨⟨a, s⟩, rfl⟩ :=
      IsLocalization.mk'_surjective (U.2.primeIdealOf ⟨x, hU⟩).asIdeal.primeCompl o
    have hs : IsUnit (A.X.presheaf.germ U.1 x hU s) := IsLocalization.map_units _ s
    have hsv : v (σ s) = 1 := w.functionFieldValuation_eq_one hw hs
    have hs0 : σ s ≠ 0 := fun h0 => by rw [h0, map_zero] at hsv; exact zero_ne_one hsv
    refine ⟨σ a, σ.mem_range_self a, σ s, σ.mem_range_self s, hsv, ?_⟩
    rw [eq_div_iff hs0, hσ, hσ, ← map_mul]
    exact congrArg (algebraMap _ K) (IsLocalization.mk'_spec (A.X.presheaf.stalk x) a s)

variable {κ : Type u} [Field κ] [Algebra k κ]

/-- **Integral models of the transported flows.** Let `σ : K → Ω` be an isometric `k`-embedding for `|·|_w`. There is an affine model `B'` of `σ(K)` such that every flow `θ_i` read at the centre `x` of `w` that is integral at `x` after scaling by `π^N`, moved to `σ(K)`, has an integral model over `B'` (hypothesis (H5♭) of Statement C♭). -/
theorem exists_hasIntegralModel_transportFlowAlgHom (hA : A.FlowsFixBase) (w : A.Link)
    (hw : w.IsValuative) (σ : A.X.functionField →ₐ[k] HahnSeries ℝ κ)
    (hσ : ∀ a, Charts.absVal (σ a) = w.functionFieldValuation hw a) :
    ∃ B' : Subalgebra k (HahnSeries ℝ κ), Charts.IsAffineModelIn σ.fieldRange B' ∧
      ∀ i N, A.IsScaledIntegralAt (A.chainAt w.centre i) N w.centre →
        Charts.HasIntegralModel σ.fieldRange B' (A.transportFlowAlgHom σ hA w.centre i) := by
  set K := A.X.functionField
  set x := w.centre
  obtain ⟨B, hB, hBv, hloc⟩ := A.exists_isAffineModel_localRing w hw
  refine ⟨B.map σ, Monomialization.isAffineModelIn_map_of_isAffineModel _ σ hσ hB hBv, ?_⟩
  -- the local ring of `σ(B)` is `σ(𝒪_{X,x})`
  have hR : ∀ f, f ∈ Charts.localRing (B.map σ) ↔
      ∃ o : A.X.presheaf.stalk x, σ (algebraMap _ K o) = f := by
    intro f
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨s, hs, rfl⟩, hs1, rfl⟩
      obtain ⟨o, ho⟩ := (hloc (a / s)).1 ⟨a, ha, s, hs, by rw [← hσ]; exact hs1, rfl⟩
      exact ⟨o, by rw [ho, map_div₀]; rfl⟩
    · rintro ⟨o, rfl⟩
      obtain ⟨a, ha, s, hs, hs1, he⟩ := (hloc _).2 ⟨o, rfl⟩
      exact ⟨σ a, ⟨a, ha, rfl⟩, σ s, ⟨s, hs, rfl⟩, by rw [hσ]; exact hs1, by
        rw [he, map_div₀]⟩
  intro i N hN
  refine ⟨fun f => A.constantCoeff_transportFlow σ x i f, ?_⟩
  obtain ⟨h, hh0, hπ⟩ := A.boundary_invertible x
  have hhK : algebraMap _ K h ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hh0
  refine ⟨σ (algebraMap _ K h) ^ N, (hR _).2 ⟨h ^ N, by rw [map_pow, map_pow]⟩,
    pow_ne_zero _ ((map_ne_zero σ).2 hhK), ?_⟩
  intro f hf e
  obtain ⟨o, rfl⟩ := (hR f).1 hf
  obtain ⟨r, hr⟩ := hN h hπ o e
  refine (hR _).2 ⟨r, ?_⟩
  have hmem : σ (algebraMap _ K o) ∈ σ.fieldRange := AlgHom.mem_fieldRange.2 ⟨_, rfl⟩
  have hof : Charts.ofAmbient σ.fieldRange (σ (algebraMap _ K o)) =
      A.fieldRangeEquiv σ (algebraMap _ K o) := by
    apply Subtype.ext
    simp [Charts.ofAmbient, hmem]
  rw [Charts.seriesCoeff, transportFlowAlgHom_apply, hof, coeff_transportFlow, hr, map_mul,
    map_pow, pow_mul]

end LinkFrame

end Singularity
