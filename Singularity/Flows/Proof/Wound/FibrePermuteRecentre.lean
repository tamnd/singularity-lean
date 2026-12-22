/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Wound.FibreHomogeneity
import Singularity.Flows.Proof.Wound.LeafBasis
import Singularity.Flows.Proof.Wound.VirtualFibre

/-!
# Fibres permuted by isometries: the point map

This file is part of item F23 of the plan for the proof of Statement F (issue #1434). Let `S` be a
power series model over a state frame, with coefficients in a large valued field `P`, and let `g`
be an isometric `k`-automorphism of `P` that moves the generic point to a point `a` of the open
unit polydisc: `g(η(h)) = Φ(h)(a)` for every `h ∈ M`. Then `g` acts on the points of the open unit
polydisc through an automorphism `τ` of the closed unit polydisc with constant terms `a`: the
values of `Φ` at `τ(g(b))` are the images under `g` of the values at `b`.

## Main results

* `Singularity.Model.IsUniversalFibre.exists_recentre_of_algEquiv`: the recentring automorphism
  `τ` of a universal fibre, for a given isometry `g`.
* `Singularity.Model.valueAt_pointMap`: values move with `g` through `τ`.
* `Singularity.Model.PowerSeriesModel.exists_isUniversalFibre`: the virtual coordinates of a model
  over a state frame are a universal fibre over `k`.
* `Singularity.Model.PowerSeriesModel.exists_pointMap_of_isometry`: the point map of `g`.

## Proof

The recentring is the proof of `IsUniversalFibre.exists_recentre`, which uses its automorphism
only through the isometry and the equation `g(η(h)) = Ψ(h)(a)`. For the model, the linear parts of
the `Φ(h)` span, so some `n` of them form an invertible matrix; these `n` members are an absolute
`p`-basis of `M`, hence a separating transcendence basis, and the virtual coordinates are a
universal fibre for them. The value of `g(f)` at `g(b)` is `g` of the value of `f` at `b`, and the
value of `f ∘ τ` at `c` is the value of `f` at `τ(c)`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav
Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See
`NOTICE.md`.
-/

open MvPowerSeries NNReal

universe u

namespace Singularity

namespace Model

open Polydisc Hull

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P]
  {w : Valuation P ℝ≥0}

section Recentre

variable {B : IntermediateField k K} {m : ℕ} {η : K →ₐ[k] P} {y : Fin m → K}
  {Ψ : K →ₐ[k] MvPowerSeries (Fin m) P}

/-- **Recentring for a given isometry.** Over a large valued field of characteristic `p`, let `g`
be an isometric automorphism of `P` with `g(η(h)) = Ψ(h)(a)` for a point `a` of the open unit
polydisc. Then some automorphism `τ` of the closed unit polydisc has constant terms `a` and
`Ψ(h)(τ) = g(Ψ(h))`. -/
theorem IsUniversalFibre.exists_recentre_of_algEquiv {p : ℕ} [Fact p.Prime] [CharP P p]
    (hP : IsLargeValuedField k w) (hΨ : IsUniversalFibre w B η y Ψ) {a : Fin m → P}
    (ha : InOpenUnitPolydisc w a) (g : P ≃ₐ[k] P) (hg : ∀ x, w (g x) = w x)
    (hgη : ∀ h, g (η h) = valueAt w a (Ψ h)) :
    ∃ τ : Fin m → MvPowerSeries (Fin m) P, IsUnitPolydiscAutomorphism w τ ∧
      (∀ l, constantCoeff (τ l) = a l) ∧
      ∀ h, comp w τ (Ψ h) = MvPowerSeries.map (g : P →+* P) (Ψ h) := by
  have : ExpChar P p := (expChar_prime_iff (R := P) (Fact.out : p.Prime)).mpr inferInstance
  have := hP.isAlgClosed
  have : PerfectRing P p := PerfectField.toPerfectRing p
  have hsc := hP.isSphericallyComplete
  have hB := hΨ.isContractiveFibre.valuation_coeff_le_sup y
  have hJ := hΨ.hasConstantNorm_jacobian (p := p) hP
  have hgw : ∀ x, w ((g : P →ₐ[k] P) x) = w x := hg
  have hT := hΨ.isContractiveFibre.translateFibre hsc ha (g : P →ₐ[k] P) hgw hgη
  have hU := hΨ.mapAlgHom (g : P →ₐ[k] P) hgw
  have heq : w (Matrix.of fun l b => coeff (Finsupp.single b 1)
      (translateFibre hsc ha hΨ.isContractiveFibre (y l))).det =
      w (Matrix.of fun l b => coeff (Finsupp.single b 1)
        (((MvPowerSeries.mapAlgHom (g : P →ₐ[k] P)).comp Ψ) (y l))).det := by
    refine (valuation_det_coeff_single_comp_pointShift (p := p) hsc ha hB hJ).trans ?_
    rw [constantCoeff_jacobian]
    exact (valuation_det_coeff_single_map ((g : P →ₐ[k] P) : P →+* P) hgw _).symm
  have hΨa := hU.of_valuation_det_le hT heq.ge
  obtain ⟨τ₀, hτ₀, hτ₀0, hτ₀Ψ⟩ :=
    hΨa.exists_isUnitPolydiscAutomorphism hU.isContractiveFibre heq.le
  refine ⟨fun l => τ₀ l + C (a l), ⟨fun l u => ?_, fun l => ?_, ?_⟩, fun l => ?_, fun h => ?_⟩
  · simp only [map_add]
    exact (w.map_add _ _).trans (max_le (hτ₀.1 l u) (hasIntegralCoeffs_C (ha l).le u))
  · simp only [map_add, hτ₀0, constantCoeff_C, zero_add]
    exact ha l
  · have e : (Matrix.of fun l c => coeff (Finsupp.single c 1) (τ₀ l + C (a l))) =
        Matrix.of fun l c => coeff (Finsupp.single c 1) (τ₀ l) := by
      ext l c
      simp [coeff_C]
    rw [e]
    exact hτ₀.2.2
  · simp only [map_add, hτ₀0, constantCoeff_C, zero_add]
  · rw [← subst_comp_pointShift hsc ha (fun l => hτ₀.1 l) hτ₀0
      (isUnitBounded_of_le (hΨ.isContractiveFibre.valuation_coeff_le h))]
    exact (hτ₀Ψ h).symm

end Recentre

section PointMap

variable {m : ℕ}

/-- The point `τ(g(b))` lies in the open unit polydisc with `b`. -/
theorem inOpenUnitPolydisc_pointMap (hsc : IsSphericallyComplete w)
    {τ : Fin m → MvPowerSeries (Fin m) P} (hτ : IsUnitPolydiscAutomorphism w τ) (g : P ≃ₐ[k] P)
    (hg : ∀ x, w (g x) = w x) {b : Fin m → P} (hb : InOpenUnitPolydisc w b) :
    InOpenUnitPolydisc w fun l => valueAt w (fun i => g (b i)) (τ l) :=
  inOpenUnitPolydisc_valueAt hsc (fun l u => hτ.1 l u) hτ.2.1 fun i => by
    show w (g (b i)) < 1
    rw [hg]
    exact hb i

/-- **Values move with the isometry.** If `f(τ) = g(f)` for a bounded series `f`, then the value of
`f` at `τ(g(b))` is `g` of its value at `b`. -/
theorem valueAt_pointMap (hsc : IsSphericallyComplete w)
    {τ : Fin m → MvPowerSeries (Fin m) P} (hτ : IsUnitPolydiscAutomorphism w τ) (g : P ≃ₐ[k] P)
    (hg : ∀ x, w (g x) = w x) {f : MvPowerSeries (Fin m) P} (hf : IsUnitBounded w f)
    (hτf : comp w τ f = MvPowerSeries.map (g : P →+* P) f) {b : Fin m → P}
    (hb : InOpenUnitPolydisc w b) :
    g (valueAt w b f) = valueAt w (fun l => valueAt w (fun i => g (b i)) (τ l)) f := by
  have hgb : InOpenUnitPolydisc w fun i => g (b i) := fun i => by
    show w (g (b i)) < 1
    rw [hg]
    exact hb i
  obtain ⟨z, hz⟩ := exists_hasValueAt hsc hf hb
  rw [← valueAt_comp hsc (fun l u => hτ.1 l u) hτ.2.1 hf hgb, hτf, hz.valueAt_eq]
  exact (hz.map (g : P →+* P) hg).valueAt_eq.symm

end PointMap

namespace PowerSeriesModel

variable {p : ℕ} [Fact p.Prime] [CharP K p] [CharP P p] {v : Valuation K ℝ≥0} {η : K →ₐ[k] P}
  {n s j : ℕ} {t : Fin n → K}

/-- **Virtual coordinates of a model are a universal fibre.** Over a perfect field and a state
frame, some `n` members of `M` form a family for which the virtual coordinates of `S` are a
universal fibre over `k`. -/
theorem exists_isUniversalFibre [PerfectField k] (hS : StateFrame k p v t s)
    (S : PowerSeriesModel p w η t j) :
    ∃ y : Fin n → S.M, IsUniversalFibre w ⊥ (η.comp S.M.val) y S.Φ := by
  classical
  have : CharP S.M p :=
    (RingHom.charP_iff (algebraMap S.M K) (algebraMap S.M K).injective p).mpr ‹_›
  have hΦ := S.isVirtualCoordinates
  have hdeg := S.pDegreeLE hS
  obtain ⟨z, hz⟩ := exists_det_ne_zero_of_span_eq_top hΦ.span_range_linearCoeff_eq_top
  have hτ := hΦ.isAbsolutePBasis_of_det_ne_zero hdeg hz
  have : Algebra.EssFiniteType k S.M := essFiniteType_of_pow_mem hS.isFunctionField S.M S.pow_mem
  exact ⟨z, hΦ.isUniversalFibre hdeg (hτ.isTranscendenceBasis (k := k)).1
    (hτ.isSeparable_adjoin (k := k))⟩

/-- **The point map of an isometry.** Over a perfect field, a state frame and a large valued field,
let `g` be an isometric automorphism of `P` with `g(η(h)) = Φ(h)(a)` for a point `a` of the open
unit polydisc. Then some automorphism `τ` of the closed unit polydisc with constant terms `a`
satisfies `Φ(h)(τ) = g(Φ(h))`, and for every point `b` of the open unit polydisc, `τ(g(b))` lies in
the open unit polydisc and `g(Φ(h)(b)) = Φ(h)(τ(g(b)))`. -/
theorem exists_pointMap_of_isometry [PerfectField k] (hS : StateFrame k p v t s)
    (hP : IsLargeValuedField k w) (S : PowerSeriesModel p w η t j) (g : P ≃ₐ[k] P)
    (hg : ∀ x, w (g x) = w x) {a : Fin n → P} (ha : InOpenUnitPolydisc w a)
    (hga : ∀ h : S.M, g (η h) = valueAt w a (S.Φ h)) :
    ∃ τ : Fin n → MvPowerSeries (Fin n) P, IsUnitPolydiscAutomorphism w τ ∧
      (∀ l, constantCoeff (τ l) = a l) ∧
      (∀ h, comp w τ (S.Φ h) = MvPowerSeries.map (g : P →+* P) (S.Φ h)) ∧
      ∀ b, InOpenUnitPolydisc w b →
        InOpenUnitPolydisc w (fun l => valueAt w (fun i => g (b i)) (τ l)) ∧
          ∀ h, g (valueAt w b (S.Φ h)) =
            valueAt w (fun l => valueAt w (fun i => g (b i)) (τ l)) (S.Φ h) := by
  obtain ⟨y, hy⟩ := exists_isUniversalFibre hS S
  obtain ⟨τ, hτ, hτa, hτΦ⟩ := hy.exists_recentre_of_algEquiv (p := p) hP ha g hg hga
  have hsc := hP.isSphericallyComplete
  refine ⟨τ, hτ, hτa, hτΦ, fun b hb => ⟨inOpenUnitPolydisc_pointMap hsc hτ g hg hb, fun h => ?_⟩⟩
  exact valueAt_pointMap hsc hτ g hg
    (isUnitBounded_of_le (hy.isContractiveFibre.valuation_coeff_le h)) (hτΦ h) hb

end PowerSeriesModel

end Model

end Singularity
