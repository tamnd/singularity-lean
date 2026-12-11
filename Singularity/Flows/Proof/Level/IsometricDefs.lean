/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Inputs
import Singularity.Flows.Proof.Level.Hull

/-!
# The steps of isometric level data

This file is part 0 of item F26 of the plan for Statement F (issue #1434). It splits the input
`Singularity.Model.ExistsIsometricLevel` of the descent into steps, states each step as a
proposition, and proves the input from the steps and `Singularity.Model.ExistsHullOfModel`
(`Singularity.Model.existsIsometricLevel_of_steps`).

Throughout, `S` is a model at level `j` over an isometric embedding `η : K → P` into a large valued
field `(P, w)`, with fibre coordinates and quotient coordinates `W` of the kind `κ`
(`Singularity.Model.IsLevelModel`), and `E` is a big isometric extension of `P`.

## The data

* `Singularity.Model.LevelTower S hj W E`: the generic point of the level inside `E`. An isometric
  embedding `η' : K → E` and the fields `K' ⊆ KK`, `Kj ⊆ KKj` of `E`, with their orthonormal
  `p`-bases, an isometric evaluation `ξ` of the bounded series over `P` in `n` variables, sending
  `Φ(h)` to `η'(h)`, and an isometric evaluation `ζ` of the bounded series over `Kj` in the fibre
  variables.
* `Singularity.Model.LevelTower.TaylorData L`: the Taylor maps of the level, the expansion of
  `K` over `η'`, the model `S'` over `η'` whose coefficients are `ξ` of the divided derivatives
  of `Φ`, and the coordinate changes relating the Taylor maps.
* `TaylorData.ProjectionSurjective`, `TaylorData.AutomorphismLift` and
  `LevelTower.HenselApproximation`: the remaining fields of a tangent setting, which assemble
  with the data into `TaylorData.toTangentSetting`.
* `TaylorData.SmoothModelHull`: polydisc hulls of the subfield of `S'`, over the fibre
  restriction of its virtual coordinates shrunk to each radius below `1`.
* `TaylorData.FullHull`: a polydisc hull of `K` with the map from the tangent polydisc, with
  `FullHull.HasIndependentCoordinates`, `FullHull.IsNonContracted` and
  `FullHull.IsCountablyCovering`.
* `LevelTower.ResiduePerfectCore`: the residues of `K'(η'(K))` in the uniform perfect core of `KK`
  are residues of `K'`.

## The steps

* `ExistsSmallBaseChange`: a base change of the model to a big extension in which `η(K)` is a
  small set, keeping fibre and quotient coordinates and the deck properties, and from which
  finiteness of the deck transformations comes back.
* `ExistsLevelTower`: over every big extension there is a larger one with a level tower.
* `ExistsTaylorData`: a level tower has Taylor data.
* `TaylorDataPreservesState`: the model `S'` of Taylor data has fibre coordinates and the quotient
  coordinates of the data, of the kind `κ`, given the deck properties and genericity of `S` when
  `κ = inv`.
* `TaylorDataProjectionSurjective`, `TaylorDataAutomorphismLift` and
  `TaylorDataHenselApproximation`: the remaining fields of the tangent setting.
* `ExistsSmoothModelHull`: hulls of a base change of `S'` given by
  `Singularity.Model.ExistsHullOfModel` give, in a larger big extension, a level tower and Taylor
  data whose model has hulls.
* `ExistsCountableFullHull`: after a further extension, Taylor data have a full hull with countable
  hull parametrization that is not contracted.
* `FullHullIndependentCoordinates`: full hulls that are not contracted have independent
  coordinates.
* `LevelTowerResiduePerfectCore`: the residues of `K'(η'(K))` in the uniform perfect core of `KK`
  are residues of `K'`.
* `TaylorDataOrthonormalPreserved`: given this, the tangent setting preserves orthonormality.
* `BaseFieldTranscendence`: the transcendence facts of the base field `k(t_0, ..., t_{j-1})`.

## Main definitions

* `Singularity.Model.IsLevelModel`, `Singularity.Model.LevelTower` and
  `Singularity.Model.LevelTower.TaylorData`.
* `Singularity.Model.LevelTower.TaylorData.toTangentSetting`, `toHullSetting` and `toLevelData`.
* The steps listed above.

## Main results

* `Singularity.Model.existsIsometricLevel_of_steps`: the input `ExistsIsometricLevel` from the
  steps and `ExistsHullOfModel`.
-/

open MvPowerSeries NNReal

universe u

noncomputable section

namespace Singularity

namespace Model

open Polydisc Hull PowerSeriesModel

section Context

variable (k : Type u) {K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P]
  (p : ℕ) (v : Valuation K ℝ≥0) (w : Valuation P ℝ≥0) (η : K →ₐ[k] P) {n : ℕ} (t : Fin n → K)
  (s j : ℕ) (hj : j ≤ n)

/-- The hypotheses at a level of the descent: `s` is a state frame of `(K, v)` with `s ≤ j`, `P`
is large, `η` is isometric, and the model `S` has fibre coordinates and quotient coordinates
`W, β` of the kind `κ`. -/
structure IsLevelModel (κ : QuotientKind) (S : PowerSeriesModel p w η t j)
    (W β : Fin j → MvPowerSeries (Fin j) P) : Prop where
  stateFrame : StateFrame k p v t s
  le : s ≤ j
  isLarge : IsLargeValuedField k w
  valuation_η : ∀ g, w (η g) = v g
  hasFibreCoordinates : S.HasFibreCoordinates
  isQuotientCoordinates : S.IsQuotientCoordinates hj κ W β

end Context

section Tower

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ}

/-- The generic point of a level inside the big extension `E`, for the model `S` with quotient
coordinates `W`.

* `η' : K → E` is isometric, and `KK` is a closed small field of `E` containing `η'(K)` and the
  field `K'`. `K'` contains `P` and `η'(k(t_0, ..., t_{j-1}))`, is spherically complete and has an
  orthonormal `p`-basis `u`.
* `ξ` is an isometric ring map from the bounded series over `P` in `n` variables to `E`, the
  identity on `P`, sending `Φ(h)` to `η'(h)`. The bounded series in `W` go into `K'`, their
  quotients are dense in `K'`, and `W` goes to `u`.
* `Kj` is generated by `K'` and the images of the series in the base variables; it is spherically
  complete, and the base variables give an orthonormal `p`-basis `uj`. It is a finite extension of
  `K'` with an orthonormal basis `b` over `K'` whose `p^e`-th powers are close to `K'`.
* `KKj` is closed and contains `Kj` and the image of `ξ`, the variables give an orthonormal
  `p`-basis `εj`, and `KK = KKj ⊔ η'(K)`. The isometric ring map `ζ` from the bounded series over
  `Kj` in the fibre variables to `KKj` is the constant map on `Kj`, agrees with `ξ` on series whose
  coefficients come from the frame coefficients of a bounded series, and its quotients are dense
  in `KKj`. -/
structure LevelTower (S : PowerSeriesModel p w η t j) (hj : j ≤ n)
    (W : Fin j → MvPowerSeries (Fin j) P) (E : BigIsometricExtension k w) [ExpChar E.Q p] where
  /-- The generic embedding of `K`. -/
  η' : K →ₐ[k] E.Q
  valuation_η' : ∀ h, E.val (η' h) = w (η h)
  /-- The field of the base. -/
  K' : Subfield E.Q
  /-- The field of the tangent polydisc. -/
  KK : Subfield E.Q
  i_mem_K' : ∀ c, E.i c ∈ K'
  K'_le : K' ≤ KK
  map_mem_K' : ∀ h ∈ baseField k t j, η' h ∈ K'
  map_mem_KK : ∀ h, η' h ∈ KK
  isSphericallyComplete : IsSphericallyComplete (E.val.comap K'.subtype)
  isValuedClosed : IsValuedClosed E.val (KK : Set E.Q)
  isSmallSet : IsSmallSet E.val (KK : Set E.Q)
  /-- The orthonormal `p`-basis of `K'`. -/
  u : Fin j → K'
  isOrthonormalPBasis_u : IsOrthonormalPBasis p (E.val.comap K'.subtype) u
  /-- The generic point: bounded series over `P` in `n` variables evaluated in `E`. -/
  ξ : {f : MvPowerSeries (Fin n) P // IsUnitBounded w f} → E.Q
  ξ_add : ∀ f g h, h.1 = f.1 + g.1 → ξ h = ξ f + ξ g
  ξ_mul : ∀ f g h, h.1 = f.1 * g.1 → ξ h = ξ f * ξ g
  valuation_ξ : ∀ f, (E.val (ξ f) : ℝ) = unitNorm w f.1
  ξ_C : ∀ c f, f.1 = C c → ξ f = E.i c
  ξ_Φ : ∀ (h : S.M) f, f.1 = S.Φ h → ξ f = η' h
  ξ_mem_K' : ∀ f (g : MvPowerSeries (Fin j) P), IsUnitBounded w g →
    f.1 = extendVars hj (subst W g) → ξ f ∈ K'
  exists_div_K' : ∀ x ∈ K', x ≠ 0 → ∃ (a b : {f // IsUnitBounded w f})
    (g g' : MvPowerSeries (Fin j) P), IsUnitBounded w g ∧ IsUnitBounded w g' ∧
      a.1 = extendVars hj (subst W g) ∧ b.1 = extendVars hj (subst W g') ∧
        E.val (x - ξ a / ξ b) < E.val x
  u_eq : ∀ i f, f.1 = extendVars hj (W i) → (u i : E.Q) = ξ f
  /-- The field generated by `K'` and the series in the base variables. -/
  Kj : Subfield E.Q
  /-- The closed field of the level. -/
  KKj : Subfield E.Q
  Kj_eq : Kj = K' ⊔ Subfield.closure
    {x | ∃ (f : {f // IsUnitBounded w f}) (g : MvPowerSeries (Fin j) P),
      f.1 = extendVars hj g ∧ x = ξ f}
  isSphericallyComplete_Kj : IsSphericallyComplete (E.val.comap Kj.subtype)
  /-- The orthonormal `p`-basis of `Kj` given by the base variables. -/
  uj : Fin j → Kj
  uj_eq : ∀ i f, f.1 = X (Fin.castLE hj i) → (uj i : E.Q) = ξ f
  isOrthonormalPBasis_uj : IsOrthonormalPBasis p (E.val.comap Kj.subtype) uj
  isValuedClosed_KKj : IsValuedClosed E.val (KKj : Set E.Q)
  Kj_le_KKj : Kj ≤ KKj
  ξ_mem_KKj : ∀ f, ξ f ∈ KKj
  KK_eq : KK = KKj ⊔ η'.fieldRange.toSubfield
  /-- The orthonormal `p`-basis of `KKj` given by all variables. -/
  εj : Fin n → KKj
  εj_eq : ∀ i f, f.1 = X i → (εj i : E.Q) = ξ f
  isOrthonormalPBasis_εj : IsOrthonormalPBasis p (E.val.comap KKj.subtype) εj
  /-- Bounded series over `Kj` in the fibre variables evaluated in `KKj`. -/
  ζ : {f : MvPowerSeries (FibreIndex n j) Kj // IsUnitBounded (E.val.comap Kj.subtype) f} → KKj
  ζ_add : ∀ f g h, h.1 = f.1 + g.1 → ζ h = ζ f + ζ g
  ζ_mul : ∀ f g h, h.1 = f.1 * g.1 → ζ h = ζ f * ζ g
  valuation_ζ : ∀ f, (E.val (ζ f : E.Q) : ℝ) = unitNorm (E.val.comap Kj.subtype) f.1
  ζ_C : ∀ (c : Kj) f, f.1 = C c → (ζ f : E.Q) = c
  ζ_eq_ξ : ∀ g f, (∀ I a, a.1 = extendVars hj (frameCoeff hj g.1 I) →
    ((coeff I f.1 : Kj) : E.Q) = ξ a) → (ζ f : E.Q) = ξ g
  exists_div_ζ : ∀ (x : KKj) (ε : ℝ≥0), 0 < ε → ∃ f g, E.val ((x : E.Q) - ζ f / ζ g) < ε
  exists_basis : ∃ (d e : ℕ) (b : Fin d → E.Q),
    (∀ i, b i ∈ Kj ∧ E.val (b i) ≤ 1 ∧ ∃ c ∈ K', E.val (b i ^ p ^ e - c) < 1) ∧
    (∀ x ∈ Kj, ∃ c : Fin d → E.Q, (∀ i, c i ∈ K') ∧ x = ∑ i, c i * b i) ∧
    ∀ c : Fin d → E.Q, (∀ i, c i ∈ K') → ∀ i, E.val (c i) ≤ E.val (∑ i', c i' * b i')

namespace LevelTower

variable {S : PowerSeriesModel p w η t j} {hj : j ≤ n} {W : Fin j → MvPowerSeries (Fin j) P}
  {E : BigIsometricExtension k w} [ExpChar E.Q p]

/-- Approximation by sums `∑_s b_s a_s^(p^N)` with `b_s` in the base field, and residues of simple
roots in `K'(η'(K))` of integral polynomials over `K'`. -/
structure HenselApproximation (L : LevelTower S hj W E) : Prop where
  exists_approx : ∀ (h : K) (N : ℕ), h ≠ 0 → ∃ (r : ℕ) (b a : Fin r → K),
    (∀ s, b s ∈ baseField k t j) ∧ (∀ s, E.val (L.η' (b s * a s ^ p ^ N)) ≤ E.val (L.η' h)) ∧
      E.val (L.η' (h - ∑ s, b s * a s ^ p ^ N)) < E.val (L.η' h)
  exists_sub_lt_one : ∀ x ∈ L.K' ⊔ L.η'.fieldRange.toSubfield, ∀ g : Polynomial E.Q,
    (∀ i, g.coeff i ∈ L.K' ∧ E.val (g.coeff i) ≤ 1) → E.val x ≤ 1 → E.val (g.eval x) < 1 →
      E.val (g.derivative.eval x) = 1 → ∃ c ∈ L.K', E.val (x - c) < 1

/-- The residues of `K'(η'(K))` in the uniform perfect core of `KK` are residues of `K'`: an element
`x ∈ K'(η'(K))` with `|x| ≤ 1` such that, for one `δ < 1` and every `N`, `x` is within `δ` of the
`p^N`-th power of an element of `KK` of absolute value at most `1`, is congruent to an element of
`K'`.

The bound `δ` is uniform in `N`, because a sup norm below `1` gives one bound for all
coefficients. With a separate bound below `1` for each `N` the condition can fail. Suppose
`b_k ∈ P` have `|b_k|^(p^k) < 1` increasing to `1`, and `y` is a fibre variable. The element
`x = ξ(∑_k b_k^(p^k) y^(p^k))` has `|x| = 1`. It is within `max_(k < N) |b_k|^(p^k)` of the
`p^N`-th power of `ξ(∑_(k ≥ N) b_k^(p^(k - N)) y^(p^(k - N)))`, while `|x - c| ≥ 1` for every
`c ∈ K'`. A model with `Φ(h) = η(h) + ∑_k b_k^(p^k) y^(p^k)` puts `x = η'(h) - η(h)` in
`K'(η'(K))`. Because the `p`-basis `εj` of `KKj` is orthonormal, `x` is within `δ` of a `p^N`-th
power of `KK` for every `N` only if `|b_k|^(p^k) ≤ δ` for every `k`. So the uniform condition
excludes `x`. -/
def ResiduePerfectCore (L : LevelTower S hj W E) : Prop :=
  ∀ x ∈ L.K' ⊔ L.η'.fieldRange.toSubfield, E.val x ≤ 1 → ∀ δ : ℝ≥0, δ < 1 →
    (∀ N : ℕ, ∃ y ∈ L.KK, E.val y ≤ 1 ∧ E.val (x - y ^ p ^ N) ≤ δ) →
      ∃ c ∈ L.K', E.val (x - c) < 1

/-- The Taylor data of a level tower `L`.

* `taylor : KK → E[[X]]` in `n` variables is a ring map with constant terms the identity,
  coefficients bounded by the absolute value and `taylor(ε_m) = ε_m + X_m` for an orthonormal
  `p`-basis `ε` of `KK`. On `η'(K)` it is the expansion of a map `Φ` of `K`, with constant terms
  `η'` and coefficients bounded by `|η'(h)|`. Virtual coordinates are asked of `S'` only.
* `base i = taylor(u_i) - u_i` are the base series.
* `S'` is a model at level `j` over `η'`, expanding the same subfield as `S`, whose coefficient of
  `Φ'(h)` at `I` is `ξ` of the divided derivative of order `I` of `Φ(h)`. The base map of `S'`
  factors through `W'` by bounded series `β'`.
* `tayj` is a Taylor map of `KKj` with `tayj(εj_m) = εj_m + X_m`, and `taylor` is `tayj` followed
  by the substitution of the integral series `c` with constant terms `0`. The base series are the images of `W'` under this substitution. The series `c` are not asked to
  form a quotient polydisc: Taylor maps are unique, so `c_m = taylor(εj_m) - εj_m`, and the
  constant term of the Jacobian of `c` is the determinant of the derivatives of the `εj_a` along
  `ε`. This determinant is `0` whenever `KK ≠ KKj`, since otherwise the `εj_a` would be a
  `p`-basis of `KK`, and then `KK = KK^(p^N)(εj) ⊆ KKj` for `N` with `KK^(p^N) ⊆ KKj`.
* `tay'` is a Taylor map of `K'` in the `j` base variables with `tay'(u_m) = u_m + X_m`, and
  `taylor` on `K'` is `tay'` followed by the substitution of the base series. -/
structure TaylorData (L : LevelTower S hj W E) where
  /-- The orthonormal `p`-basis of `KK`. -/
  ε : Fin n ⊕ Fin 0 → L.KK
  isOrthonormalPBasis_ε : IsOrthonormalPBasis p (E.val.comap L.KK.subtype) ε
  /-- The Taylor map of the tangent polydisc. -/
  taylor : L.KK →+* MvPowerSeries (Fin n ⊕ Fin 0) E.Q
  constantCoeff_taylor : ∀ x, constantCoeff (taylor x) = x
  taylor_ε : ∀ m, taylor (ε m) = C (ε m : E.Q) + X m
  valuation_coeff_taylor_le : ∀ x u, E.val (coeff u (taylor x)) ≤ E.val x
  /-- The expansion of `K` over `η'` in the first `n` tangent variables. -/
  Φ : K →ₐ[k] MvPowerSeries (Fin n) E.Q
  constantCoeff_Φ : ∀ h, constantCoeff (Φ h) = L.η' h
  valuation_coeff_Φ_le : ∀ h u, E.val (coeff u (Φ h)) ≤ E.val (L.η' h)
  taylor_map : ∀ h, taylor ⟨L.η' h, L.map_mem_KK h⟩ = subst (fun m => X (Sum.inl m)) (Φ h)
  /-- The Taylor series of the base coordinates, without their constant terms. -/
  base : Fin j → MvPowerSeries (Fin n ⊕ Fin 0) E.Q
  base_eq : ∀ i, base i = taylor ⟨L.u i, L.K'_le (L.u i).2⟩ - C (L.u i : E.Q)
  /-- The model over `η'`. -/
  S' : PowerSeriesModel p E.val L.η' t j
  M_eq : S'.M = S.M
  coeff_Φ : ∀ (h : S.M) (h' : S'.M) (I : Fin n →₀ ℕ) f, (h' : K) = h →
    f.1 = hasseDeriv I (S.Φ h) → coeff I (S'.Φ h') = L.ξ f
  /-- The Taylor map of `KKj`. -/
  tayj : L.KKj →+* MvPowerSeries (Fin n) E.Q
  constantCoeff_tayj : ∀ x, constantCoeff (tayj x) = x
  tayj_εj : ∀ m, tayj (L.εj m) = C (L.εj m : E.Q) + X m
  valuation_coeff_tayj_le : ∀ x u, E.val (coeff u (tayj x)) ≤ E.val x
  /-- The coordinate change from the Taylor map of `KKj` to `taylor`. -/
  c : Fin n → MvPowerSeries (Fin n ⊕ Fin 0) E.Q
  valuation_coeff_c_le : ∀ m u, E.val (coeff u (c m)) ≤ 1
  constantCoeff_c : ∀ m, constantCoeff (c m) = 0
  taylor_eq : ∀ (x : L.KKj) (hx : (x : E.Q) ∈ L.KK), taylor ⟨x, hx⟩ = subst c (tayj x)
  /-- The quotient coordinates of `S'`. -/
  W' : Fin j → MvPowerSeries (Fin j) E.Q
  /-- The factorisation of the base map of `S'`. -/
  β' : Fin j → MvPowerSeries (Fin j) E.Q
  baseMap_eq : ∀ m, IsUnitBounded E.val (β' m) ∧ S'.baseMap hj m = subst W' (β' m)
  base_eq_subst : ∀ i, base i = subst c (extendVars hj (W' i))
  /-- The Taylor map of `K'` in the base variables. -/
  tay' : L.K' →+* MvPowerSeries (Fin j) E.Q
  constantCoeff_tay' : ∀ x, constantCoeff (tay' x) = x
  tay'_u : ∀ m, tay' (L.u m) = C (L.u m : E.Q) + X m
  valuation_coeff_tay'_le : ∀ x u, E.val (coeff u (tay' x)) ≤ E.val x
  taylor_eq_subst_base : ∀ x : L.K', taylor ⟨x, L.K'_le x.2⟩ = subst base (tay' x)

namespace TaylorData

variable {L : LevelTower S hj W E} (Y : L.TaylorData)

/-- The base series of Taylor data preserve sup norms, and their values reach every point of the
open unit polydisc of a big extension at a point of the open unit polydisc. -/
structure ProjectionSurjective : Prop where
  unitNorm_subst_base : ∀ g : MvPowerSeries (Fin j) E.Q, IsUnitBounded E.val g →
    unitNorm E.val (subst Y.base g) = unitNorm E.val g
  exists_hasValueAt_base : ∀ (E' : BigIsometricExtension k E.val) (z : Fin j → E'.Q),
    (∀ i, E'.val (z i) < 1) → ∃ a : Fin n ⊕ Fin 0 → E'.Q, (∀ m, E'.val (a m) < 1) ∧
      ∀ i, HasValueAt E'.val a (MvPowerSeries.map (E'.i : E.Q →+* E'.Q) (Y.base i)) (z i)

/-- An isometry of a big extension fixing `η'(K)` is undone on the Taylor series of `η'(K)` by a
unit polydisc automorphism of the tangent polydisc fixing the origin, and acts on the base series by
one of the base polydisc. -/
structure AutomorphismLift : Prop where
  exists_automorphism : ∀ (E' : BigIsometricExtension k E.val) (g : E'.Q ≃ₐ[k] E'.Q),
    IsIsometryFixing E'.val (Set.range fun h => E'.i (L.η' h)) g →
    ∃ (τ : Fin n ⊕ Fin 0 → MvPowerSeries (Fin n ⊕ Fin 0) E'.Q)
      (σ : Fin j → MvPowerSeries (Fin j) E'.Q),
      IsUnitPolydiscAutomorphism E'.val τ ∧ (∀ m, constantCoeff (τ m) = 0) ∧
      IsUnitPolydiscAutomorphism E'.val σ ∧ (∀ i, constantCoeff (σ i) = 0) ∧
      (∀ h, subst τ (MvPowerSeries.map ((g : E'.Q →+* E'.Q).comp (E'.i : E.Q →+* E'.Q))
          (Y.taylor ⟨L.η' h, L.map_mem_KK h⟩)) =
        MvPowerSeries.map (E'.i : E.Q →+* E'.Q) (Y.taylor ⟨L.η' h, L.map_mem_KK h⟩)) ∧
      ∀ i, subst τ (MvPowerSeries.map ((g : E'.Q →+* E'.Q).comp (E'.i : E.Q →+* E'.Q))
          (Y.base i)) =
        subst (fun i' => MvPowerSeries.map (E'.i : E.Q →+* E'.Q) (Y.base i')) (σ i)

variable {Y}

/-- The tangent setting of Taylor data, with perfect field the image of `P` and constants the base
field. -/
def toTangentSetting (hP : IsLargeValuedField k w) (hs : Y.ProjectionSurjective)
    (ha : Y.AutomorphismLift) (hg : L.HenselApproximation) :
    TangentSetting p E.val L.η' n 0 j where
  B₀ := baseField k t j
  P₀ := (E.i : P →+* E.Q).fieldRange
  K' := L.K'
  KK := L.KK
  algebraMap_mem c := RingHom.mem_fieldRange.mpr ⟨algebraMap k P c, E.i.commutes c⟩
  exists_pow_eq x hx := by
    obtain ⟨a, rfl⟩ := RingHom.mem_fieldRange.mp hx
    have := hP.isAlgClosed
    obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq a (expChar_pos E.Q p)
    exact ⟨E.i b, RingHom.mem_fieldRange.mpr ⟨b, rfl⟩, by rw [← map_pow, hb]; rfl⟩
  exists_valuation_eq r := by
    obtain ⟨a, ha⟩ := hP.surjective r
    exact ⟨E.i a, RingHom.mem_fieldRange.mpr ⟨a, rfl⟩, by rw [E.val_i, ha]⟩
  P₀_le x hx := by
    obtain ⟨a, rfl⟩ := RingHom.mem_fieldRange.mp hx
    exact L.i_mem_K' a
  K'_le := L.K'_le
  map_mem_K' := L.map_mem_K'
  map_mem_KK := L.map_mem_KK
  isSphericallyComplete := L.isSphericallyComplete
  isValuedClosed := L.isValuedClosed
  isSmallSet := L.isSmallSet
  u := L.u
  isOrthonormalPBasis_u := L.isOrthonormalPBasis_u
  ε := Y.ε
  isOrthonormalPBasis_ε := Y.isOrthonormalPBasis_ε
  taylor := Y.taylor
  constantCoeff_taylor := Y.constantCoeff_taylor
  taylor_ε := Y.taylor_ε
  valuation_coeff_taylor_le := Y.valuation_coeff_taylor_le
  Φ := Y.Φ
  constantCoeff_Φ := Y.constantCoeff_Φ
  valuation_coeff_Φ_le := Y.valuation_coeff_Φ_le
  taylor_map := Y.taylor_map
  base := Y.base
  base_eq := Y.base_eq
  unitNorm_subst_base := hs.unitNorm_subst_base
  exists_hasValueAt_base := hs.exists_hasValueAt_base
  exists_automorphism := ha.exists_automorphism
  exists_approx := hg.exists_approx
  exists_sub_lt_one := hg.exists_sub_lt_one

variable (Y)

/-- Polydisc hulls of the subfield of the model `S'` of Taylor data over the base field in
`n - j` variables, one for each `π` with `0 < |π| < 1`, over the restriction of the virtual
coordinates of `S'` to the fibre over the origin shrunk to radius `|π|`
(`Singularity.Model.PowerSeriesModel.IsFibreHull`). -/
structure SmoothModelHull where
  /-- The hulls of the subfield of `S'`. -/
  Hj : ∀ π : E.Q, 0 < E.val π → E.val π < 1 →
    PolydiscHull E.val L.η' Y.S'.M (baseField k t j) (n - j)
  isFibreHull_Hj : ∀ π (hπ : 0 < E.val π) (hπ' : E.val π < 1), Y.S'.IsFibreHull π (Hj π hπ hπ')

/-- A polydisc hull of `K` over the base field in `n - j` variables, with a map from the tangent
polydisc to the hull polydisc sending the Taylor series of `η'(h)` to the hull series of `h` and
the base series to `0`. -/
structure FullHull where
  /-- The hull of `K`. -/
  H : PolydiscHull E.val L.η' ⊤ (baseField k t j) (n - j)
  /-- The map from the tangent polydisc to the hull polydisc. -/
  lift : Fin n ⊕ Fin 0 → MvPowerSeries (Fin (n - j)) E.Q
  valuation_coeff_lift_le : ∀ a u, E.val (coeff u (lift a)) ≤ 1
  constantCoeff_lift : ∀ a, constantCoeff (lift a) = 0
  subst_lift_taylor : ∀ h : K, subst lift (Y.taylor ⟨L.η' h, L.map_mem_KK h⟩) = H.ex ⟨h, trivial⟩
  subst_lift_base : ∀ i, subst lift (Y.base i) = (0 : MvPowerSeries (Fin (n - j)) E.Q)

variable {Y}

/-- Some combinations over `E.Q` of the nonconstant parts `ex(h) - η'(h)` of the hull series,
with integral coefficients, are independent on the unit polydisc (compare
`Singularity.Hull.HullSetting.exists_independent`). -/
def FullHull.HasIndependentCoordinates (Z : Y.FullHull) : Prop :=
  ∃ y : Fin (n - j) → MvPowerSeries (Fin (n - j)) E.Q,
    (∀ l, y l ∈ Submodule.span E.Q
        (Set.range fun h : (⊤ : IntermediateField k K) => Z.H.ex h - C (L.η' (h : K))) ∧
      ∀ u, E.val (coeff u (y l)) ≤ 1) ∧
      ∀ (G : MvPolynomial (Fin (n - j)) E.Q) (u : Fin (n - j) →₀ ℕ),
        (E.val (G.coeff u) : ℝ) ≤ unitNorm E.val (MvPolynomial.aeval y G)

/-- The full hull is not contracted: some combinations `v_s` over `E.Q` of the nonconstant parts
`ex(h) - η'(h)` of the hull series, with integral coefficients, give every hull variable `X_l` as
an integral polynomial in the `v_s` up to coefficients of absolute value below `1`. Hull series
composed with an integral linear map that is not invertible over the integers, such as
`X_1 ↦ λ X_0 + μ X_1` with `|μ| < 1` and a residue of `λ` transcendental over the residues of the
coefficients, keep the fields of a full hull and, for a small radius, countable covering, while
the reductions of all integral combinations then lie in the residue field polynomials in `X_0`
alone. The scalars range over `E.Q`, as in the virtual coordinates of `S'`, which supply these
combinations: their linear parts are exact and, after shrinking the lift, their other
coefficients are below `1`. -/
def FullHull.IsNonContracted (Z : Y.FullHull) : Prop :=
  ∃ (r : ℕ) (v : Fin r → MvPowerSeries (Fin (n - j)) E.Q),
    (∀ s, v s ∈ Submodule.span E.Q
        (Set.range fun h : (⊤ : IntermediateField k K) => Z.H.ex h - C (L.η' (h : K))) ∧
      ∀ u, E.val (coeff u (v s)) ≤ 1) ∧
      ∀ l, ∃ G : MvPolynomial (Fin r) E.Q, (∀ u, E.val (G.coeff u) ≤ 1) ∧
        ∀ u, E.val (coeff u ((X l : MvPowerSeries (Fin (n - j)) E.Q) -
          MvPolynomial.aeval v G)) < 1

/-- Countable hull parametrization for the full hull, within a fixed relative distance `c > 0` of
`η'` (compare `Singularity.Hull.HullSetting.HasCountableHullParametrization`). -/
def FullHull.IsCountablyCovering (Z : Y.FullHull) : Prop :=
  ∃ c : ℝ≥0, 0 < c ∧ ∀ E' : BigIsometricExtension k E.val, ∃ S : Set (K →ₐ[k] E'.Q), S.Countable ∧
    ∀ φ : K →ₐ[k] E'.Q, (∀ h, E'.val (φ h - E'.i (L.η' h)) ≤ c * E'.val (E'.i (L.η' h))) →
      (∀ h ∈ baseField k t j, φ h = E'.i (L.η' h)) → ∃ φ' ∈ S, ∃ g : E'.Q ≃ₐ[k] E'.Q,
        IsTrivialOnGraded E'.val g ∧ (∀ h, g (E'.i (L.η' h)) = φ' h) ∧
          ∃ z : Fin (n - j) → E'.Q, (∀ l, E'.val (z l) < 1) ∧ ∀ h : K, ∃ y : E'.Q,
            HasValueAt E'.val z (MvPowerSeries.map (E'.i : E.Q →+* E'.Q) (Z.H.ex ⟨h, trivial⟩))
              y ∧ φ h = g y

/-- The hull setting of Taylor data with a full hull. -/
def toHullSetting (hP : IsLargeValuedField k w) (hs : Y.ProjectionSurjective)
    (ha : Y.AutomorphismLift) (hg : L.HenselApproximation)
    (htr : Algebra.trdeg (baseField k t j) K ≤ (n - j : ℕ) ∧
      (n : Cardinal.{u}) = Algebra.trdeg k K ∧ ∃ y : Fin (n - j) → K,
        AlgebraicIndependent (baseField k t j) y ∧
          Algebra.IsSeparable (IntermediateField.adjoin (baseField k t j) (Set.range y)) K)
    (Z : Y.FullHull) (hI : Z.HasIndependentCoordinates) :
    HullSetting p E.val L.η' n 0 j (n - j) where
  toTangentSetting := toTangentSetting hP hs ha hg
  isLarge := E.isLarge
  trdeg_le := htr.1
  natCast_eq_trdeg := htr.2.1
  exists_isSeparable := htr.2.2
  H := Z.H
  lift := Z.lift
  valuation_coeff_lift_le := Z.valuation_coeff_lift_le
  constantCoeff_lift := Z.constantCoeff_lift
  subst_lift_taylor := Z.subst_lift_taylor
  subst_lift_base := Z.subst_lift_base
  exists_independent := hI

end TaylorData

end LevelTower

end Tower

variable (k : Type u) [Field k] (p : ℕ)

/-- **The base field** (step of item F26). For a separating transcendence basis `t` of `K` over
`k` and `j ≤ n`, `K` has transcendence degree at most `n - j` over `k(t_0, ..., t_{j-1})`, `n` is
the transcendence degree of `K` over `k`, and `K` is separable over the field generated over
`k(t_0, ..., t_{j-1})` by `n - j` algebraically independent elements. -/
def BaseFieldTranscendence : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] {n : ℕ} (t : Fin n → K) (j : ℕ), j ≤ n →
    IsTranscendenceBasis k t → Algebra.IsSeparable (IntermediateField.adjoin k (Set.range t)) K →
      Algebra.trdeg (baseField k t j) K ≤ (n - j : ℕ) ∧
        (n : Cardinal.{u}) = Algebra.trdeg k K ∧ ∃ y : Fin (n - j) → K,
          AlgebraicIndependent (baseField k t j) y ∧
            Algebra.IsSeparable (IntermediateField.adjoin (baseField k t j) (Set.range y)) K

/-- **A small base change** (step of item F26). The model has a base change `S₀` to a big
extension `E₀` in which `η(K)` is a small set. `S₀` keeps fibre coordinates and quotient
coordinates of the kind `κ`, it has the deck properties when `S` has, and finitely many deck
transformations of `S₀` give finitely many of `S` when `S` has the deck properties. -/
def ExistsSmallBaseChange : Prop :=
  ∀ (K : Type u) [Field K] [CharP K p] [Algebra k K] (v : Valuation K ℝ≥0) {n : ℕ}
    (t : Fin n → K) (s j : ℕ) (hj : j ≤ n) (P : Type u) [Field P] [Algebra k P]
    (w : Valuation P ℝ≥0) (η : K →ₐ[k] P) (κ : QuotientKind) (S : PowerSeriesModel p w η t j)
    (W β : Fin j → MvPowerSeries (Fin j) P), IsLevelModel k p v w η t s j hj κ S W β →
    ∃ (E₀ : BigIsometricExtension k w) (S₀ : PowerSeriesModel p E₀.val (E₀.i.comp η) t j),
      S.IsBaseChange E₀ S₀ ∧ IsSmallSet E₀.val (Set.range (E₀.i.comp η)) ∧
        S₀.HasFibreCoordinates ∧ S₀.HasQuotientCoordinates hj κ ∧
          (S.DeckProperties hj → S₀.DeckProperties hj) ∧
            (S₀.DeckTransformationsFinite hj → S.DeckProperties hj →
              S.DeckTransformationsFinite hj)

/-- **Level towers** (step of item F26). Every big extension `E₁` lies, isometrically over `P`, in
a big extension `E` with a level tower. -/
def ExistsLevelTower : Prop :=
  ∀ (K : Type u) [Field K] [CharP K p] [Algebra k K] (v : Valuation K ℝ≥0) {n : ℕ}
    (t : Fin n → K) (s j : ℕ) (hj : j ≤ n) (P : Type u) [Field P] [Algebra k P]
    (w : Valuation P ℝ≥0) (η : K →ₐ[k] P) (κ : QuotientKind) (S : PowerSeriesModel p w η t j)
    (W β : Fin j → MvPowerSeries (Fin j) P), IsLevelModel k p v w η t s j hj κ S W β →
    IsSmallSet w (Set.range η) → ∀ E₁ : BigIsometricExtension k w,
      ∃ (E : BigIsometricExtension k w) (_ : ExpChar E.Q p) (e : E₁.Q →ₐ[k] E.Q),
        (∀ x, E.val (e x) = E₁.val x) ∧ (∀ c, e (E₁.i c) = E.i c) ∧
          Nonempty (LevelTower S hj W E)

/-- **Taylor data** (step of item F26). Every level tower has Taylor data. -/
def ExistsTaylorData : Prop :=
  ∀ (K : Type u) [Field K] [CharP K p] [Algebra k K] (v : Valuation K ℝ≥0) {n : ℕ}
    (t : Fin n → K) (s j : ℕ) (hj : j ≤ n) (P : Type u) [Field P] [Algebra k P]
    (w : Valuation P ℝ≥0) (η : K →ₐ[k] P) (κ : QuotientKind) (S : PowerSeriesModel p w η t j)
    (W β : Fin j → MvPowerSeries (Fin j) P), IsLevelModel k p v w η t s j hj κ S W β →
    ∀ (E : BigIsometricExtension k w) [ExpChar E.Q p] (L : LevelTower S hj W E),
      Nonempty L.TaylorData

/-- **Taylor data keep the state** (step of item F26). The model `S'` of Taylor data has fibre
coordinates, and `W', β'` are quotient coordinates of the kind `κ` for it, given the deck
properties and genericity of `S` when `κ = inv` (`Singularity.Model.PowerSeriesModel.IsGeneric`).
Genericity is asked for `inv` because the separation of `W'` at the generic point is carried from
the origin by an isometry moving one generic point to another. -/
def TaylorDataPreservesState : Prop :=
  ∀ (K : Type u) [Field K] [CharP K p] [Algebra k K] (v : Valuation K ℝ≥0) {n : ℕ}
    (t : Fin n → K) (s j : ℕ) (hj : j ≤ n) (P : Type u) [Field P] [Algebra k P]
    (w : Valuation P ℝ≥0) (η : K →ₐ[k] P) (κ : QuotientKind) (S : PowerSeriesModel p w η t j)
    (W β : Fin j → MvPowerSeries (Fin j) P), IsLevelModel k p v w η t s j hj κ S W β →
    (κ = .inv → S.DeckProperties hj ∧ S.IsGeneric) →
    ∀ (E : BigIsometricExtension k w) [ExpChar E.Q p] (L : LevelTower S hj W E)
      (Y : L.TaylorData), Y.S'.HasFibreCoordinates ∧ Y.S'.IsQuotientCoordinates hj κ Y.W' Y.β'

/-- **Projections** (step of item F26). The base series of Taylor data preserve sup norms and
reach every point of the open unit polydisc. -/
def TaylorDataProjectionSurjective : Prop :=
  ∀ (K : Type u) [Field K] [CharP K p] [Algebra k K] (v : Valuation K ℝ≥0) {n : ℕ}
    (t : Fin n → K) (s j : ℕ) (hj : j ≤ n) (P : Type u) [Field P] [Algebra k P]
    (w : Valuation P ℝ≥0) (η : K →ₐ[k] P) (κ : QuotientKind) (S : PowerSeriesModel p w η t j)
    (W β : Fin j → MvPowerSeries (Fin j) P), IsLevelModel k p v w η t s j hj κ S W β →
    ∀ (E : BigIsometricExtension k w) [ExpChar E.Q p] (L : LevelTower S hj W E)
      (Y : L.TaylorData), Y.ProjectionSurjective

/-- **Automorphism lifts** (step of item F26). When `W', β'` are quotient coordinates of the kind
`κ` for `S'`, isometries fixing `η'(K)` lift to automorphisms of the tangent polydisc. -/
def TaylorDataAutomorphismLift : Prop :=
  ∀ (K : Type u) [Field K] [CharP K p] [Algebra k K] (v : Valuation K ℝ≥0) {n : ℕ}
    (t : Fin n → K) (s j : ℕ) (hj : j ≤ n) (P : Type u) [Field P] [Algebra k P]
    (w : Valuation P ℝ≥0) (η : K →ₐ[k] P) (κ : QuotientKind) (S : PowerSeriesModel p w η t j)
    (W β : Fin j → MvPowerSeries (Fin j) P), IsLevelModel k p v w η t s j hj κ S W β →
    ∀ (E : BigIsometricExtension k w) [ExpChar E.Q p] (L : LevelTower S hj W E)
      (Y : L.TaylorData), Y.S'.IsQuotientCoordinates hj κ Y.W' Y.β' → Y.AutomorphismLift

/-- **Hensel approximation** (step of item F26). Level towers have the approximation by the base
field and the residues of simple roots. -/
def TaylorDataHenselApproximation : Prop :=
  ∀ (K : Type u) [Field K] [CharP K p] [Algebra k K] (v : Valuation K ℝ≥0) {n : ℕ}
    (t : Fin n → K) (s j : ℕ) (hj : j ≤ n) (P : Type u) [Field P] [Algebra k P]
    (w : Valuation P ℝ≥0) (η : K →ₐ[k] P) (κ : QuotientKind) (S : PowerSeriesModel p w η t j)
    (W β : Fin j → MvPowerSeries (Fin j) P), IsLevelModel k p v w η t s j hj κ S W β →
    ∀ (E : BigIsometricExtension k w) [ExpChar E.Q p] (L : LevelTower S hj W E),
      L.HenselApproximation

variable {k p} in
/-- The model `S` has, over the big extension `E₁`, a base change with hulls over the base field
lying over the fibre restriction of its virtual coordinates shrunk to every radius `|π| < 1`: the
conclusion of `Singularity.Model.ExistsHullOfModel` at `E₁`. -/
def PowerSeriesModel.HasHullOver {K P : Type u} [Field K] [Field P] [Algebra k K] [Algebra k P]
    {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K}
    (S : PowerSeriesModel p w η t j) (E₁ : BigIsometricExtension k w) : Prop :=
  ∃ S₁ : PowerSeriesModel p E₁.val (E₁.i.comp η) t j, S.IsBaseChange E₁ S₁ ∧
    ∀ π : E₁.Q, 0 < E₁.val π → E₁.val π < 1 →
      ∃ H : PolydiscHull E₁.val (E₁.i.comp η) S₁.M (baseField k t j) (n - j), S₁.IsFibreHull π H

/-- **The hull of the model** (step of item F26). Let a base change of the model `S'` of Taylor
data to a big extension `E₁` of `E` have hulls, one for each radius (the conclusion of
`Singularity.Model.ExistsHullOfModel` for `S'`). Then `E` lies, isometrically over `P`, in a big
extension `E'` with a level tower and Taylor data whose model has hulls. The hulls are carried
from `E₁` to `E'` with the tower and its Taylor data. -/
def ExistsSmoothModelHull : Prop :=
  ∀ (K : Type u) [Field K] [CharP K p] [Algebra k K] (v : Valuation K ℝ≥0) {n : ℕ}
    (t : Fin n → K) (s j : ℕ) (hj : j ≤ n) (P : Type u) [Field P] [Algebra k P]
    (w : Valuation P ℝ≥0) (η : K →ₐ[k] P) (κ : QuotientKind) (S : PowerSeriesModel p w η t j)
    (W β : Fin j → MvPowerSeries (Fin j) P), IsLevelModel k p v w η t s j hj κ S W β →
    ∀ (E : BigIsometricExtension k w) [ExpChar E.Q p] (L : LevelTower S hj W E)
      (Y : L.TaylorData) (E₁ : BigIsometricExtension k E.val), Y.S'.HasHullOver E₁ →
      ∃ (E' : BigIsometricExtension k w) (_ : ExpChar E'.Q p) (e : E.Q →ₐ[k] E'.Q),
        (∀ x, E'.val (e x) = E.val x) ∧ (∀ c, e (E.i c) = E'.i c) ∧
          ∃ (L' : LevelTower S hj W E') (Y' : L'.TaylorData), Nonempty Y'.SmoothModelHull

/-- **The full hull** (step of item F26). Every big extension `E₁` lies, isometrically over `P`, in
a big extension `E₂` such that Taylor data in every larger big extension have a full hull with
countable hull parametrization that is not contracted. -/
def ExistsCountableFullHull : Prop :=
  ∀ (K : Type u) [Field K] [CharP K p] [Algebra k K] (v : Valuation K ℝ≥0) {n : ℕ}
    (t : Fin n → K) (s j : ℕ) (hj : j ≤ n) (P : Type u) [Field P] [Algebra k P]
    (w : Valuation P ℝ≥0) (η : K →ₐ[k] P) (κ : QuotientKind) (S : PowerSeriesModel p w η t j)
    (W β : Fin j → MvPowerSeries (Fin j) P), IsLevelModel k p v w η t s j hj κ S W β →
    ∀ E₁ : BigIsometricExtension k w, ∃ (E₂ : BigIsometricExtension k w)
      (e₁ : E₁.Q →ₐ[k] E₂.Q), (∀ x, E₂.val (e₁ x) = E₁.val x) ∧ (∀ c, e₁ (E₁.i c) = E₂.i c) ∧
      ∀ (E : BigIsometricExtension k w) [ExpChar E.Q p] (e : E₂.Q →ₐ[k] E.Q),
        (∀ x, E.val (e x) = E₂.val x) → (∀ c, e (E₂.i c) = E.i c) →
        ∀ (L : LevelTower S hj W E) (Y : L.TaylorData),
          ∃ Z : Y.FullHull, Z.IsCountablyCovering ∧ Z.IsNonContracted

/-- **Independent coordinates** (step of item F26). A full hull that is not contracted has
independent coordinates: the reductions of the `v_s` generate the hull variables, so some `n - j`
of them are algebraically independent over the residue field. -/
def FullHullIndependentCoordinates : Prop :=
  ∀ (K : Type u) [Field K] [CharP K p] [Algebra k K] (v : Valuation K ℝ≥0) {n : ℕ}
    (t : Fin n → K) (s j : ℕ) (hj : j ≤ n) (P : Type u) [Field P] [Algebra k P]
    (w : Valuation P ℝ≥0) (η : K →ₐ[k] P) (κ : QuotientKind) (S : PowerSeriesModel p w η t j)
    (W β : Fin j → MvPowerSeries (Fin j) P), IsLevelModel k p v w η t s j hj κ S W β →
    ∀ (E : BigIsometricExtension k w) [ExpChar E.Q p] (L : LevelTower S hj W E)
      (Y : L.TaylorData) (Z : Y.FullHull), Z.IsNonContracted → Z.HasIndependentCoordinates

/-- **The perfect core of the residues** (step of item F26). In a level tower the residues of
`K'(η'(K))` in the uniform perfect core of `KK` are residues of `K'`
(`Singularity.Model.LevelTower.ResiduePerfectCore`). -/
def LevelTowerResiduePerfectCore : Prop :=
  ∀ (K : Type u) [Field K] [CharP K p] [Algebra k K] (v : Valuation K ℝ≥0) {n : ℕ}
    (t : Fin n → K) (s j : ℕ) (hj : j ≤ n) (P : Type u) [Field P] [Algebra k P]
    (w : Valuation P ℝ≥0) (η : K →ₐ[k] P) (κ : QuotientKind) (S : PowerSeriesModel p w η t j)
    (W β : Fin j → MvPowerSeries (Fin j) P), IsLevelModel k p v w η t s j hj κ S W β →
    ∀ (E : BigIsometricExtension k w) [ExpChar E.Q p] (L : LevelTower S hj W E),
      L.ResiduePerfectCore

/-- **Orthonormality over the base** (step of item F26). When the residues of `K'(η'(K))` in the
uniform perfect core of `KK` are residues of `K'`, the tangent setting of Taylor data preserves
orthonormality (`Singularity.Hull.TangentSetting.OrthonormalPreserved`). The condition is needed.
Let `x ∈ K'(η'(K))` have `|x| = 1` and `|x - c| ≥ 1` for every `c ∈ K'`, and let the nonconstant
coefficients of its Taylor series be at most some `δ < 1`. Then `x` is orthonormal to `1` over
`K'`, while `x · taylor(1) - taylor(x)` has sup norm at most `δ` although its coefficient `x` has
absolute value `1`. By the orthonormal `p`-basis of `KK`, such an `x` is within `δ` of a
`p^N`-th power for every `N`. -/
def TaylorDataOrthonormalPreserved : Prop :=
  ∀ (K : Type u) [Field K] [CharP K p] [Algebra k K] (v : Valuation K ℝ≥0) {n : ℕ}
    (t : Fin n → K) (s j : ℕ) (hj : j ≤ n) (P : Type u) [Field P] [Algebra k P]
    (w : Valuation P ℝ≥0) (η : K →ₐ[k] P) (κ : QuotientKind) (S : PowerSeriesModel p w η t j)
    (W β : Fin j → MvPowerSeries (Fin j) P) (hS : IsLevelModel k p v w η t s j hj κ S W β),
    ∀ (E : BigIsometricExtension k w) [ExpChar E.Q p] (L : LevelTower S hj W E)
      (Y : L.TaylorData) (hs : Y.ProjectionSurjective) (ha : Y.AutomorphismLift)
      (hg : L.HenselApproximation), L.ResiduePerfectCore →
      (LevelTower.TaylorData.toTangentSetting hS.isLarge hs ha hg).OrthonormalPreserved

/-- The steps of item F26: isometric level data from a model with quotient coordinates. -/
structure IsometricLevelSteps : Prop where
  baseFieldTranscendence : BaseFieldTranscendence k
  existsSmallBaseChange : ExistsSmallBaseChange k p
  existsLevelTower : ExistsLevelTower k p
  existsTaylorData : ExistsTaylorData k p
  taylorDataPreservesState : TaylorDataPreservesState k p
  taylorDataProjectionSurjective : TaylorDataProjectionSurjective k p
  taylorDataAutomorphismLift : TaylorDataAutomorphismLift k p
  taylorDataHenselApproximation : TaylorDataHenselApproximation k p
  existsSmoothModelHull : ExistsSmoothModelHull k p
  existsCountableFullHull : ExistsCountableFullHull k p
  fullHullIndependentCoordinates : FullHullIndependentCoordinates k p
  levelTowerResiduePerfectCore : LevelTowerResiduePerfectCore k p
  taylorDataOrthonormalPreserved : TaylorDataOrthonormalPreserved k p

namespace LevelTower

variable {k p}

variable {K P : Type u} [Field K] [Field P] [Algebra k K] [Algebra k P] {w : Valuation P ℝ≥0}
  {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n} {κ : QuotientKind}
  {S : PowerSeriesModel p w η t j} {W β : Fin j → MvPowerSeries (Fin j) P}
  {E : BigIsometricExtension k w} [ExpChar E.Q p] {L : LevelTower S hj W E}

/-- The level data of a level tower with Taylor data, hulls and the remaining properties. The
model of the level over `P` is `S`. -/
def TaylorData.toLevelData (Y : L.TaylorData) (hP : IsLargeValuedField k w)
    (hsmall : IsSmallSet w (Set.range η)) (hF : S.HasFibreCoordinates)
    (hQ : S.IsQuotientCoordinates hj κ W β) (hs : Y.ProjectionSurjective)
    (ha : Y.AutomorphismLift) (hg : L.HenselApproximation)
    (htr : Algebra.trdeg (baseField k t j) K ≤ (n - j : ℕ) ∧
      (n : Cardinal.{u}) = Algebra.trdeg k K ∧ ∃ y : Fin (n - j) → K,
        AlgebraicIndependent (baseField k t j) y ∧
          Algebra.IsSeparable (IntermediateField.adjoin (baseField k t j) (Set.range y)) K)
    (Z : Y.FullHull) (hI : Z.HasIndependentCoordinates) (hC : Z.IsCountablyCovering)
    (hF' : Y.S'.HasFibreCoordinates) (hQ' : Y.S'.IsQuotientCoordinates hj κ Y.W' Y.β')
    (V : Y.SmoothModelHull) : LevelData p E.val L.η' t j hj κ where
  P₀ := P
  w₀ := w
  isLarge₀ := hP
  η₀ := η
  valuation_η₀ h := (L.valuation_η' h).symm
  isSmallSet_η₀ := hsmall
  S₀ := S
  hasFibreCoordinates₀ := hF
  W₀ := W
  β₀ := β
  isQuotientCoordinates₀ := hQ
  i₀ := E.i
  valuation_i₀ := E.val_i
  T := TaylorData.toHullSetting hP hs ha hg htr Z hI
  hasCountableHullParametrization := hC
  coe_P₀ := by
    ext x
    exact RingHom.mem_fieldRange
  B₀_eq := rfl
  ξ := L.ξ
  ξ_add := L.ξ_add
  ξ_mul := L.ξ_mul
  valuation_ξ := L.valuation_ξ
  ξ_C := L.ξ_C
  ξ_Φ := L.ξ_Φ
  ξ_mem_K' := L.ξ_mem_K'
  exists_div_K' := L.exists_div_K'
  u_eq := L.u_eq
  Kj := L.Kj
  KKj := L.KKj
  Kj_eq := L.Kj_eq
  isSphericallyComplete_Kj := L.isSphericallyComplete_Kj
  uj := L.uj
  uj_eq := L.uj_eq
  isOrthonormalPBasis_uj := L.isOrthonormalPBasis_uj
  isValuedClosed_KKj := L.isValuedClosed_KKj
  Kj_le_KKj := L.Kj_le_KKj
  ξ_mem_KKj := L.ξ_mem_KKj
  KK_eq := L.KK_eq
  εj := L.εj
  εj_eq := L.εj_eq
  isOrthonormalPBasis_εj := L.isOrthonormalPBasis_εj
  ζ := L.ζ
  ζ_add := L.ζ_add
  ζ_mul := L.ζ_mul
  valuation_ζ := L.valuation_ζ
  ζ_C := L.ζ_C
  ζ_eq_ξ := L.ζ_eq_ξ
  exists_div_ζ := L.exists_div_ζ
  S := Y.S'
  hasFibreCoordinates := hF'
  M_eq := Y.M_eq
  coeff_Φ := Y.coeff_Φ
  tayj := Y.tayj
  constantCoeff_tayj := Y.constantCoeff_tayj
  tayj_εj := Y.tayj_εj
  valuation_coeff_tayj_le := Y.valuation_coeff_tayj_le
  c := Y.c
  valuation_coeff_c_le := Y.valuation_coeff_c_le
  constantCoeff_c := Y.constantCoeff_c
  taylor_eq := Y.taylor_eq
  W := Y.W'
  β := Y.β'
  isQuotientCoordinates := hQ'
  base_eq := Y.base_eq_subst
  tay' := Y.tay'
  constantCoeff_tay' := Y.constantCoeff_tay'
  tay'_u := Y.tay'_u
  valuation_coeff_tay'_le := Y.valuation_coeff_tay'_le
  taylor_eq_subst_base := Y.taylor_eq_subst_base
  Hj := V.Hj
  isFibreHull_Hj := V.isFibreHull_Hj

end LevelTower

variable {k p}

/-- **Isometric level data from the steps** (item F26, part 0). The steps and the hulls of models
give the input `Singularity.Model.ExistsIsometricLevel`.

The model is first base changed to a big extension `E₀` in which `η(K)` is small; this model
`S₀` is the model of the level data over its second large field. The full hull step gives a big
extension `E₂` of `E₀`, and a level tower with Taylor data lives in a big extension `E` of `E₂`.
`ExistsHullOfModel` applied to the model `S'` of the Taylor data gives hulls of a base change of
`S'`, and the hull step carries them to a big extension `E'` of `E`, with a new level tower and new
Taylor data, to which the remaining steps apply. -/
theorem existsIsometricLevel_of_steps (h : IsometricLevelSteps k p)
    (hH : ExistsHullOfModel k p) : ExistsIsometricLevel k p := by
  intro K _ _ _ v n t s j hj hfr hsj P _ _ w η hP hη S κ hF hQ hD
  obtain ⟨W, β, hQ⟩ := hQ
  have hS : IsLevelModel k p v w η t s j hj κ S W β := ⟨hfr, hsj, hP, hη, hF, hQ⟩
  obtain ⟨E₀, S₀, hb₀, hsmall, hF₀, ⟨W₀, β₀, hQ₀⟩, hD₀, hfin⟩ :=
    h.existsSmallBaseChange K v t s j hj P w η κ S W β hS
  have hη₀ : ∀ g, E₀.val ((E₀.i.comp η) g) = v g := fun g => by
    rw [AlgHom.comp_apply, E₀.val_i, hη]
  have hS₀ : IsLevelModel k p v E₀.val (E₀.i.comp η) t s j hj κ S₀ W₀ β₀ :=
    ⟨hfr, hsj, E₀.isLarge, hη₀, hF₀, hQ₀⟩
  have hD' : κ = .inv → S₀.DeckProperties hj ∧ S₀.IsGeneric := fun hκ =>
    ⟨hD₀ (hD hκ).1, (hD hκ).2.of_isBaseChange hb₀⟩
  obtain ⟨E₂, -, -, -, hfull⟩ :=
    h.existsCountableFullHull K v t s j hj E₀.Q E₀.val (E₀.i.comp η) κ S₀ W₀ β₀ hS₀
      (BigIsometricExtension.self E₀.isLarge)
  obtain ⟨E, _, e₂, he₂, hc₂, ⟨L⟩⟩ :=
    h.existsLevelTower K v t s j hj E₀.Q E₀.val (E₀.i.comp η) κ S₀ W₀ β₀ hS₀ hsmall E₂
  obtain ⟨Y⟩ := h.existsTaylorData K v t s j hj E₀.Q E₀.val (E₀.i.comp η) κ S₀ W₀ β₀ hS₀ E L
  obtain ⟨hF', -⟩ := h.taylorDataPreservesState K v t s j hj E₀.Q E₀.val (E₀.i.comp η) κ S₀
    W₀ β₀ hS₀ hD' E L Y
  obtain ⟨E₁, hhull⟩ := hH K v t s j hfr hsj E.Q E.val L.η' E.isLarge
    (fun g => by rw [L.valuation_η', hη₀]) Y.S' hF'
  obtain ⟨E', _, e₃, he₃, hc₃, L', Y', ⟨V⟩⟩ :=
    h.existsSmoothModelHull K v t s j hj E₀.Q E₀.val (E₀.i.comp η) κ S₀ W₀ β₀ hS₀ E L Y E₁
      hhull
  obtain ⟨hF', hQ'⟩ := h.taylorDataPreservesState K v t s j hj E₀.Q E₀.val (E₀.i.comp η) κ S₀
    W₀ β₀ hS₀ hD' E' L' Y'
  have hs := h.taylorDataProjectionSurjective K v t s j hj E₀.Q E₀.val (E₀.i.comp η) κ S₀ W₀ β₀
    hS₀ E' L' Y'
  have ha := h.taylorDataAutomorphismLift K v t s j hj E₀.Q E₀.val (E₀.i.comp η) κ S₀ W₀ β₀ hS₀
    E' L' Y' hQ'
  have hg := h.taylorDataHenselApproximation K v t s j hj E₀.Q E₀.val (E₀.i.comp η) κ S₀ W₀ β₀
    hS₀ E' L'
  obtain ⟨Z, hC, hN⟩ := hfull E' (e₃.comp e₂) (fun x => by rw [AlgHom.comp_apply, he₃, he₂])
    (fun c => by rw [AlgHom.comp_apply, hc₂, hc₃]) L' Y'
  have hI := h.fullHullIndependentCoordinates K v t s j hj E₀.Q E₀.val (E₀.i.comp η) κ S₀ W₀ β₀
    hS₀ E' L' Y' Z hN
  have hpc := h.levelTowerResiduePerfectCore K v t s j hj E₀.Q E₀.val (E₀.i.comp η) κ S₀ W₀ β₀
    hS₀ E' L'
  have hO := h.taylorDataOrthonormalPreserved K v t s j hj E₀.Q E₀.val (E₀.i.comp η) κ S₀ W₀ β₀
    hS₀ E' L' Y' hs ha hg hpc
  have htr := h.baseFieldTranscendence K t j hj hfr.isTranscendenceBasis hfr.isSeparable
  refine ⟨E'.Q, inferInstance, inferInstance, inferInstance, E'.val, L'.η',
    Y'.toLevelData E₀.isLarge hsmall hF₀ hQ₀ hs ha hg htr Z hI hC hF' hQ' V,
    fun g => by rw [L'.valuation_η', hη₀], hO, hD₀, hfin⟩

end Model

end Singularity
