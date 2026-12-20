/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Wound.RecentredFibre

/-!
# Homogeneity of universal fibres

Part of the descent on levels in the plan for Statement F (issue #1434, Handbook Section 19.3).
Let `Ψ` be a universal fibre over `B` for `η` and `y`, with coefficients in a large valued field
`P` of characteristic `p`, and let `J` be the Jacobian of the family `Ψ(y)`.

* Constant norm. At a point `a` of the open unit polydisc, some `g` trivial on the graded ring
  carries `η` to the values `Ψ(a)`, so the translate `Ψ(X + a)` is a contractive fibre for
  `g ∘ η`, and `g(Ψ)` is a universal one. The determinant of the linear part of the translate is
  `J(a)`, and that of `g(Ψ)` has the absolute value `|J(0)|`. The volume inequality gives
  `|J(a)| ≤ |J(0)|` at every point, so `J` has constant absolute value.
* Recentring. With constant norm, the two determinants have the same absolute value. The volume
  equality makes the translate universal, and `g(Ψ)` is the translate after an automorphism `τ₀`
  of the closed unit polydisc fixing the origin. So `τ = τ₀ + a` is an automorphism with
  constant terms `a` and `Ψ(τ) = g(Ψ)`.

## Main results

* `Singularity.Model.UniversalFibreIsHomogeneous`: the statement.
* `Singularity.Model.IsUniversalFibre.hasConstantNorm_jacobian`: the Jacobian has constant norm.
* `Singularity.Model.IsUniversalFibre.exists_recentre`: the recentring automorphism.
* `Singularity.Model.universalFibreIsHomogeneous`: universal fibres are homogeneous.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

universe u

namespace Singularity

namespace Model

open Polydisc Hull

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P]
  {w : Valuation P ℝ≥0} {B : IntermediateField k K} {m : ℕ}

/-- The Jacobian of a family whose coefficients are bounded by `C` is bounded on the closed unit
polydisc: it is a determinant of bounded series. -/
theorem isUnitBounded_jacobian {F : Fin m → MvPowerSeries (Fin m) P} {C : ℝ≥0}
    (hF : ∀ l u, w (coeff u (F l)) ≤ C) : IsUnitBounded w (jacobian F) := by
  let M : Matrix (Fin m) (Fin m) (unitBoundedSubring (Fin m) w) := Matrix.of fun a b =>
    ⟨pderiv b (F a), isUnitBounded_of_le (valuation_coeff_pderiv_le (hF a) b)⟩
  have h : jacobian F = (unitBoundedSubring (Fin m) w).subtype M.det := by
    rw [RingHom.map_det]
    rfl
  rw [h]
  exact M.det.2

/-- An isometric ring map of the coefficients keeps the absolute value of the determinant of the
linear part of a family. -/
theorem valuation_det_coeff_single_map (g : P →+* P) (hg : ∀ x, w (g x) = w x)
    (F : Fin m → MvPowerSeries (Fin m) P) :
    w (Matrix.of fun l b => coeff (Finsupp.single b 1) (MvPowerSeries.map g (F l))).det =
      w (Matrix.of fun l b => coeff (Finsupp.single b 1) (F l)).det := by
  rw [det_coeff_single_map g F]
  exact hg _

/-- The members of a contractive fibre at `y` have coefficients bounded by the largest of the
`|ι(y_l)|`. -/
theorem IsContractiveFibre.valuation_coeff_le_sup {ι : K →ₐ[k] P}
    {Ψ : K →ₐ[k] MvPowerSeries (Fin m) P} (hΨ : IsContractiveFibre w B ι Ψ) (y : Fin m → K)
    (l : Fin m) (u : Fin m →₀ ℕ) :
    w (coeff u (Ψ (y l))) ≤ Finset.univ.sup fun l => w (ι (y l)) :=
  (hΨ.valuation_coeff_le _ u).trans
    (Finset.le_sup (f := fun l => w (ι (y l))) (Finset.mem_univ l))

variable {η : K →ₐ[k] P} {y : Fin m → K} {Ψ : K →ₐ[k] MvPowerSeries (Fin m) P}

/-- **Constant norm.** Over a large valued field of characteristic `p`, the Jacobian of the
family `Ψ(y)` of a universal fibre has constant absolute value on the closed unit polydisc. -/
theorem IsUniversalFibre.hasConstantNorm_jacobian {p : ℕ} [Fact p.Prime] [CharP P p]
    (hP : IsLargeValuedField k w) (hΨ : IsUniversalFibre w B η y Ψ) :
    HasConstantNorm w (jacobian fun l => Ψ (y l)) := by
  have : ExpChar P p := (expChar_prime_iff (R := P) (Fact.out : p.Prime)).mpr inferInstance
  have := hP.isAlgClosed
  have : PerfectRing P p := PerfectField.toPerfectRing p
  have hsc := hP.isSphericallyComplete
  have hB := hΨ.isContractiveFibre.valuation_coeff_le_sup y
  have h0 : constantCoeff (jacobian fun l => Ψ (y l)) ≠ 0 := by
    rw [constantCoeff_jacobian]
    exact hΨ.det_ne_zero
  refine hasConstantNorm_of_forall_valueAt hP (isUnitBounded_jacobian hB) h0 fun a ha => ?_
  obtain ⟨g, hg, hgη⟩ := hΨ.isContractiveFibre.exists_algEquiv (p := p) hP ha
  have hgw : ∀ x, w ((g : P →ₐ[k] P) x) = w x := fun x => hg.valuation_eq x
  have hle := (hΨ.mapAlgHom (g : P →ₐ[k] P) hgw).valuation_det_le
    (hΨ.isContractiveFibre.translateFibre hsc ha (g : P →ₐ[k] P) hgw hgη)
  have e1 := det_coeff_single_comp_pointShift (p := p) hsc ha hB
  have e2 := valuation_det_coeff_single_map ((g : P →ₐ[k] P) : P →+* P) hgw fun l => Ψ (y l)
  rw [constantCoeff_jacobian, ← e1, ← e2]
  exact hle

/-- **Recentring.** Over a large valued field of characteristic `p`, every point `a` of the open
unit polydisc has an automorphism `g` of `P` trivial on the graded ring with `g(η(h)) = Ψ(h)(a)`,
an automorphism `τ` of the closed unit polydisc with constant terms `a` and `Ψ(h)(τ) = g(Ψ(h))`,
and the translate `Ψ(h)(X + a)` is a universal fibre for `g ∘ η`. -/
theorem IsUniversalFibre.exists_recentre {p : ℕ} [Fact p.Prime] [CharP P p]
    (hP : IsLargeValuedField k w) (hΨ : IsUniversalFibre w B η y Ψ) {a : Fin m → P}
    (ha : InOpenUnitPolydisc w a) :
    ∃ (g : P ≃ₐ[k] P) (τ : Fin m → MvPowerSeries (Fin m) P)
      (Ψa : K →ₐ[k] MvPowerSeries (Fin m) P),
      IsTrivialOnGraded w g ∧ (∀ h, g (η h) = valueAt w a (Ψ h)) ∧
      IsUnitPolydiscAutomorphism w τ ∧ (∀ l, constantCoeff (τ l) = a l) ∧
      (∀ h, comp w τ (Ψ h) = MvPowerSeries.map (g : P →+* P) (Ψ h)) ∧
      (∀ h, Ψa h = comp w (pointShift a) (Ψ h)) ∧
      IsUniversalFibre w B ((g : P →ₐ[k] P).comp η) y Ψa := by
  have : ExpChar P p := (expChar_prime_iff (R := P) (Fact.out : p.Prime)).mpr inferInstance
  have := hP.isAlgClosed
  have : PerfectRing P p := PerfectField.toPerfectRing p
  have hsc := hP.isSphericallyComplete
  have hB := hΨ.isContractiveFibre.valuation_coeff_le_sup y
  have hJ := hΨ.hasConstantNorm_jacobian (p := p) hP
  obtain ⟨g, hg, hgη⟩ := hΨ.isContractiveFibre.exists_algEquiv (p := p) hP ha
  have hgw : ∀ x, w ((g : P →ₐ[k] P) x) = w x := fun x => hg.valuation_eq x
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
  refine ⟨g, fun l => τ₀ l + C (a l), translateFibre hsc ha hΨ.isContractiveFibre, hg, hgη,
    ⟨fun l u => ?_, fun l => ?_, ?_⟩, fun l => ?_, fun h => ?_, fun h => rfl, hΨa⟩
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

variable (k) (p : ℕ)

/-- **Homogeneity of universal fibres.** For every large valued field `P` of characteristic `p`
and every universal fibre `Ψ` over `B` for `η` and `y`, the Jacobian of `Ψ(y)` has constant
absolute value, and every point `a` of the open unit polydisc has an automorphism `g` of `P`
trivial on the graded ring with `g(η(h)) = Ψ(h)(a)`, an automorphism `τ` of the closed unit
polydisc with constant terms `a` and `Ψ(h)(τ) = g(Ψ(h))`, and the translate `Ψ(h)(X + a)` is a
universal fibre over `B` for `g ∘ η` and `y`. -/
def UniversalFibreIsHomogeneous : Prop :=
  ∀ [Fact p.Prime] (K P : Type u) [Field K] [Field P] [Algebra k K] [Algebra k P] [CharP P p]
    (w : Valuation P ℝ≥0), IsLargeValuedField k w → ∀ {m : ℕ} (B : IntermediateField k K)
    (η : K →ₐ[k] P) (y : Fin m → K) (Ψ : K →ₐ[k] MvPowerSeries (Fin m) P),
    IsUniversalFibre w B η y Ψ →
      HasConstantNorm w (jacobian fun a => Ψ (y a)) ∧
      ∀ a : Fin m → P, InOpenUnitPolydisc w a →
        ∃ (g : P ≃ₐ[k] P) (τ : Fin m → MvPowerSeries (Fin m) P)
          (Ψa : K →ₐ[k] MvPowerSeries (Fin m) P),
          IsTrivialOnGraded w g ∧ (∀ h, g (η h) = valueAt w a (Ψ h)) ∧
          IsUnitPolydiscAutomorphism w τ ∧ (∀ l, constantCoeff (τ l) = a l) ∧
          (∀ h, comp w τ (Ψ h) = MvPowerSeries.map (g : P →+* P) (Ψ h)) ∧
          (∀ h, Ψa h = comp w (pointShift a) (Ψ h)) ∧
          IsUniversalFibre w B ((g : P →ₐ[k] P).comp η) y Ψa

/-- **Universal fibres are homogeneous**, with no further input. -/
theorem universalFibreIsHomogeneous : UniversalFibreIsHomogeneous k p := by
  intro _ K P _ _ _ _ _ w hP m B η y Ψ hΨ
  exact ⟨hΨ.hasConstantNorm_jacobian (p := p) hP, fun a ha => hΨ.exists_recentre (p := p) hP ha⟩

end Model

end Singularity
