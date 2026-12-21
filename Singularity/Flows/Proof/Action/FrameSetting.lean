/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Action.LevelCurve
import Singularity.Flows.Proof.Frame.Reduced

/-!
# Frame settings

This file is the first part of the frame setting adapter of item F31 of the plan for Statement F
(issue #1434). A frame setting holds the data of a curve setting
(`Singularity.Arc.CurveSetting`) without the lift of the action and the scale, together with an
orthonormal flag of the ring of the curve, the reduction ideal of the flag, the tensor norm
condition and the Taylor data of a generic frame setting (`Singularity.Arc.GenericFrameSetting`).
The flows of item F31 and the curve of item CoI pass from a frame setting to a subring of its ring,
and only then choose a lift and a scale.

* Fields. As in a curve setting, `(P, w)` is a large valued field with an isometric embedding
  `η : K → P`, and `P₀ ⊆ K'` and `N` are subfields of `P`, with an orthonormal `p`-basis `u` of
  `K'`, Gauss points and the extension of isometries on `N`.
* Tensor norm. For every `D`, the fields `η(K)^(p^D) ⊆ η(K)` and `N^(p^D)` satisfy the tensor norm
  condition (`Singularity.Arc.HasTensorNorm`).
* Flag. `L` is a lower triangular matrix over `K'` with nonzero diagonal in `P₀`, and the flag
  vectors `x_a = ∑_l L_{al} η(h_l)` (`Singularity.Hull.flagVec`) are orthonormal over `K'` and give
  an affinoid presentation of the ring `A` over `K'`.
* Reduction ideal. `I` is the set of reductions to the residue field of `K'` of the polynomials
  `G` with coefficients in the valuation ring of `K'` and `|G(x)| < 1`. At a level it is the
  reduction ideal of an orthonormal flag frame
  (`Singularity.Hull.OrthonormalFlagFrame.reductionIdeal`).
* Taylor data. A Taylor map of `A`, base series, the orthonormality of the Taylor series over
  bounded series in the base series, and an induced pair (`Singularity.Arc.IsInducedPair`) for
  every isometry of `P` fixing `η(K)`. The ring of analytic functions of the frame is not a field
  of the structure: an isometry acts on the Taylor series through its induced pair `(τ, σ)`, by
  `f ↦ τ^* (h f)`.

With a lift `D` and a scale `λ`, a frame setting gives a curve setting
(`Singularity.Arc.FrameSetting.toCurveSetting`) and a generic frame setting of it
(`Singularity.Arc.FrameSetting.toGenericFrameSetting`).

## Main definitions

* `Singularity.Arc.FrameSetting`: a frame setting of `(K, v)` over `k`.
* `Singularity.Arc.FrameSetting.evalVec`: the value of a polynomial at the flag vectors.
* `Singularity.Arc.FrameSetting.toCurveSetting`: the curve setting with a lift and a scale.
* `Singularity.Arc.FrameSetting.toGenericFrameSetting`: its generic frame setting.
* `Singularity.Arc.FrameSetting.ActsSatisfying`: every isometry fixing `η(K)` has an induced pair
  with a given property.
* `Singularity.Arc.FrameSetting.MapsUnitBallIntoBoundedSpan`: an induced pair maps the unit ball
  of a subring into the bounded span of its Taylor series modulo the open unit ball.
* `Singularity.Arc.FrameSetting.ResiduePointsCountable`: the residues of the points of the curve
  at the flag vectors form a countable set.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

noncomputable section

universe u

namespace Singularity

namespace Arc

open Polydisc Hull Model

section Defs

variable (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] {K : Type u} [Field K] [Algebra k K]
  (v : Valuation K ℝ≥0)

/-- A frame setting of `(K, v)` over `k`: the data of a curve setting without the lift and the
scale, an orthonormal flag `x_a = ∑_l L_{al} η(h_l)` of the ring `A` over `K'`, the reduction
ideal `I` of the flag, the tensor norm condition, and the Taylor data of a generic frame setting
with an induced pair for every isometry fixing `η(K)`. -/
structure FrameSetting where
  /-- The large field. -/
  P : Type u
  [instField : Field P]
  [instAlgebra : Algebra k P]
  [instCharP : CharP P p]
  /-- The absolute value of the large field. -/
  w : Valuation P ℝ≥0
  isLarge : IsLargeValuedField k w
  /-- The embedding of `K`. -/
  η : K →ₐ[k] P
  iso : ∀ g, w (η g) = v g
  /-- The perfect subfield onto all values. -/
  P₀ : Subfield P
  /-- The field of constants. -/
  K' : Subfield P
  /-- The closed small field holding the coefficients. -/
  N : Subfield P
  /-- The ring of the frame. -/
  A : Subring P
  scal : IsPerfectFullValueGroup w p P₀
  algebraMap_mem : ∀ c : k, algebraMap k P c ∈ P₀
  P₀_le : P₀ ≤ K'
  A_le : A ≤ N.toSubring
  mem_A : ∀ g, η g ∈ A
  isValuedClosed_N : IsValuedClosed w (N : Set P)
  isValuedClosed_K' : IsValuedClosed w (K' : Set P)
  approx : ∀ (g : K) (e : ℕ) (Z : P), Z ∈ N → ∀ s : ℝ≥0, w (η g - Z ^ p ^ e) < s →
    ∃ a : K, w (η (g - a ^ p ^ e)) < s
  /-- The length of the orthonormal `p`-basis of `K'`. -/
  j : ℕ
  /-- The orthonormal `p`-basis of `K'`. -/
  u : Fin j → K'
  isOrthonormalPBasis_u : IsOrthonormalPBasis p (w.comap K'.subtype) u
  hasGaussPoints : HasGaussPoints (k := k) w (N : Set P)
  isSmallSet : IsSmallSet w (N : Set P)
  extend : ExtendsIsometries k w N
  const : ∀ g : K, g ≠ 0 → ∃ e : ℕ, ∃ c ∈ K', w (η g ^ p ^ e - c) < w (η g) ^ p ^ e
  tens : ∀ D : ℕ, HasTensorNorm w (iterateFrobeniusImage p D η.fieldRange.toSubfield)
    η.fieldRange.toSubfield (iterateFrobeniusImage p D N)
  /-- The size of the flag. -/
  M : ℕ
  /-- The elements of `K` of the flag. -/
  h : Fin M → K
  /-- The triangular matrix of the flag. -/
  L : Matrix (Fin M) (Fin M) P
  L_mem : ∀ a l, L a l ∈ K'
  diag_mem : ∀ a, L a a ∈ P₀
  diag_ne_zero : ∀ a, L a a ≠ 0
  lower : ∀ a l, a < l → L a l = 0
  orthonormal_flagVec : ∀ c : Fin M → P, (∀ a, c a ∈ K') → ∀ a,
    w (c a) ≤ w (∑ b, c b * flagVec L η h b)
  aff : IsAffinoidPresentation w K' A (flagVec L η h)
  /-- The reduction ideal of the flag. -/
  I : Ideal (MvPolynomial (Fin M) (LargeField.ResidueField (w.comap K'.subtype)))
  mem_I : ∀ Gb, Gb ∈ I ↔ ∃ G : MvPolynomial (Fin M) (w.comap K'.subtype).valuationSubring,
    w (MvPolynomial.eval₂ (K'.subtype.comp (algebraMap _ K')) (flagVec L η h) G) < 1 ∧
      MvPolynomial.map (IsLocalRing.residue _) G = Gb
  /-- The number of variables of the Taylor map. -/
  n : ℕ
  /-- The Taylor map of the ring of the frame. -/
  taylor : A →+* MvPowerSeries (Fin n) P
  constantCoeff_taylor : ∀ y, constantCoeff (taylor y) = y
  valuation_coeff_taylor_le : ∀ y e, w (coeff e (taylor y)) ≤ w y
  /-- The base series. -/
  base : Fin j → MvPowerSeries (Fin n) P
  constantCoeff_base : ∀ i, constantCoeff (base i) = 0
  taylor_u : ∀ i, taylor ⟨u i, aff.2.2.1 (u i).2⟩ = C (u i : P) + base i
  unitNorm_subst_base : ∀ f : MvPowerSeries (Fin j) P, IsUnitBounded w f →
    unitNorm w (subst base f) = unitNorm w f
  le_closure : ∀ y : A, (y : P) ∈
    valuedClosure w (Subring.closure ((K' : Set P) ∪ Set.range η) : Set P)
  bestApprox_K' : ∀ (r : ℕ) (e : Fin r → P),
    (∀ i, ∃ (m : ℕ) (c : Fin m → K') (g : Fin m → K), e i = ∑ l, (c l : P) * η (g l)) →
    (∀ a : Fin r → K', w (∑ i, (a i : P) * e i) = rowNorm (w.comap K'.subtype) a) →
    ∀ g : K, ∃ z : Fin r → K', ∀ y : Fin r → K',
      w (η g - ∑ i, (z i : P) * e i) ≤ w (η g - ∑ i, (y i : P) * e i)
  orthonormal_taylor : ∀ (r : ℕ) (y : Fin r → A), (∀ s, w (y s) ≤ 1) →
    (∀ c : Fin r → P, (∀ s, c s ∈ K') → ∀ s, w (c s) ≤ w (∑ b, c b * y b)) →
    ∀ c : Fin r → MvPowerSeries (Fin j) P, (∀ s, IsUnitBounded w (c s)) →
      ∀ s, unitNorm w (c s) ≤ unitNorm w (∑ b, subst base (c b) * taylor (y b))
  induced : ∀ g : P ≃ₐ[k] P, IsIsometryFixing w (Set.range η) g →
    ∃ τ σ, IsInducedPair w η mem_A taylor base g τ σ

attribute [instance] FrameSetting.instField FrameSetting.instAlgebra FrameSetting.instCharP

end Defs

namespace FrameSetting

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [Algebra k K]
  {v : Valuation K ℝ≥0} (U : FrameSetting k p v)

/-- The field `K'` lies in the ring of the frame. -/
theorem mem_A_of_mem_K' {x : U.P} (hx : x ∈ U.K') : x ∈ U.A :=
  U.aff.2.2.1 hx

/-- The flag vectors lie in the ring of the frame. -/
theorem flagVec_mem (a : Fin U.M) : flagVec U.L U.η U.h a ∈ U.A :=
  (U.aff.1 a).1

/-- The flag vectors have absolute value at most `1`. -/
theorem valuation_flagVec_le_one (a : Fin U.M) : U.w (flagVec U.L U.η U.h a) ≤ 1 :=
  (U.aff.1 a).2

/-- The value at the flag vectors of a polynomial with coefficients in the valuation ring of
`K'`. -/
def evalVec (G : MvPolynomial (Fin U.M) (U.w.comap U.K'.subtype).valuationSubring) : U.P :=
  MvPolynomial.eval₂ (U.K'.subtype.comp (algebraMap _ U.K')) (flagVec U.L U.η U.h) G

/-- The reduction ideal is the set of reductions of the polynomials `G` with coefficients in the
valuation ring of `K'` and `|G(x)| < 1`. -/
theorem mem_I_iff {Gb : MvPolynomial (Fin U.M) (LargeField.ResidueField (U.w.comap U.K'.subtype))} :
    Gb ∈ U.I ↔ ∃ G : MvPolynomial (Fin U.M) (U.w.comap U.K'.subtype).valuationSubring,
      U.w (U.evalVec G) < 1 ∧ MvPolynomial.map (IsLocalRing.residue _) G = Gb :=
  U.mem_I Gb

/-- **The curve setting of a frame setting** with the lift `D` and the scale `λ`. Its ring is the
ring of the frame, with the flag vectors as generators. -/
def toCurveSetting (D : ℕ → U.A → U.A) (hga : IsLiftOfGaAction U.w U.K' U.A D) (lam : U.P)
    (hlam : lam ∈ U.P₀) (hne : lam ≠ 0) : CurveSetting k p v where
  P := U.P
  w := U.w
  isLarge := U.isLarge
  η := U.η
  iso := U.iso
  P₀ := U.P₀
  K' := U.K'
  N := U.N
  A := U.A
  scal := U.scal
  algebraMap_mem := U.algebraMap_mem
  P₀_le := U.P₀_le
  A_le := U.A_le
  mem_A := U.mem_A
  isValuedClosed_N := U.isValuedClosed_N
  isValuedClosed_K' := U.isValuedClosed_K'
  approx := U.approx
  j := U.j
  u := U.u
  isOrthonormalPBasis_u := U.isOrthonormalPBasis_u
  hasGaussPoints := U.hasGaussPoints
  isSmallSet := U.isSmallSet
  extend := U.extend
  r := U.M
  gen := flagVec U.L U.η U.h
  aff := U.aff
  const := U.const
  D := D
  ga := hga
  lam := lam
  lam_mem := hlam
  lam_ne := hne

/-- **The generic frame setting of the curve setting of a frame setting.** None of its fields
mention the lift or the scale. -/
def toGenericFrameSetting (D : ℕ → U.A → U.A) (hga : IsLiftOfGaAction U.w U.K' U.A D)
    (lam : U.P) (hlam : lam ∈ U.P₀) (hne : lam ≠ 0) :
    GenericFrameSetting (U.toCurveSetting D hga lam hlam hne) where
  n := U.n
  taylor := U.taylor
  constantCoeff_taylor := U.constantCoeff_taylor
  valuation_coeff_taylor_le := U.valuation_coeff_taylor_le
  base := U.base
  constantCoeff_base := U.constantCoeff_base
  taylor_u := U.taylor_u
  unitNorm_subst_base := U.unitNorm_subst_base
  le_closure := U.le_closure
  bestApprox_K' := U.bestApprox_K'
  orthonormal := U.orthonormal_taylor
  induced := U.induced

/-- Every isometry `g` of `P` fixing `η(K)` has an induced pair `(τ, σ)` with the property
`Y g τ σ`. -/
def ActsSatisfying (Y : (U.P ≃ₐ[k] U.P) → (Fin U.n → MvPowerSeries (Fin U.n) U.P) →
    (Fin U.j → MvPowerSeries (Fin U.j) U.P) → Prop) : Prop :=
  ∀ g : U.P ≃ₐ[k] U.P, IsIsometryFixing U.w (Set.range U.η) g →
    ∃ τ σ, IsInducedPair U.w U.η U.mem_A U.taylor U.base g τ σ ∧ Y g τ σ

/-- The isometry `g` acting through `τ` maps the unit ball of the subring `C` into the bounded
span of its Taylor series modulo the open unit ball: for every `y ∈ A ∩ C` with `|y| ≤ 1`, the
series `τ^*(g(taylor y))` is within less than `1` of a sum `∑_s base^*(c_s) taylor(m_s)` with
`c_s` of integral coefficients in the base variables and `m_s ∈ A ∩ C` with `|m_s| ≤ 1`. -/
def MapsUnitBallIntoBoundedSpan (C : Subring U.P) (g : U.P ≃ₐ[k] U.P)
    (τ : Fin U.n → MvPowerSeries (Fin U.n) U.P) : Prop :=
  ∀ y : U.A, (y : U.P) ∈ C → U.w y ≤ 1 → ∃ (s : ℕ) (c : Fin s → MvPowerSeries (Fin U.j) U.P)
    (m : Fin s → U.A), (∀ i, HasIntegralCoeffs U.w (c i) ∧ (m i : U.P) ∈ C ∧ U.w (m i) ≤ 1) ∧
      unitNorm U.w (subst τ (MvPowerSeries.map (g : U.P →+* U.P) (U.taylor y)) -
        ∑ i, subst U.base (c i) * U.taylor (m i)) < 1

/-- The residues of the points of the curve at the flag vectors form a countable set: there is a
countable set `S` of tuples such that every point `y` of `A` bounded and close to the inclusion,
with `|y(η(g)) - η(g)| ≤ c |η(g)|` for some `c < 1`, has its values at the flag vectors within
less than `1` of some tuple of `S`. -/
def ResiduePointsCountable : Prop :=
  ∃ S : Set (Fin U.M → U.P), S.Countable ∧ ∀ y : U.A →+* U.P,
    IsBoundedCloseToInclusion U.w U.K' U.A y →
      (∃ c : ℝ≥0, c < 1 ∧ ∀ g, U.w (y ⟨U.η g, U.mem_A g⟩ - U.η g) ≤ c * U.w (U.η g)) →
        ∃ z ∈ S, ∀ a, U.w (y ⟨flagVec U.L U.η U.h a, U.flagVec_mem a⟩ - z a) < 1

end FrameSetting

end Arc

end Singularity
