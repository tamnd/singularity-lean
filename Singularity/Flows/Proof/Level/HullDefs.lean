/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Model.Defs
import Singularity.Flows.Proof.PBasis.Orthonormal

/-!
# Big extensions, polydisc hulls, tangent settings and orthonormal flag frames

This file is item F20a of the plan for Statement F (issue #1434). It sets up the data attached to
a level of the descent of the proof of Statement F. The function field `K` over `k` is embedded
by `η : K → P` into a large valued field `(P, w)`. All statements about absolute values are
written with the real valuation `w`.

* Values of series. A series `f` over `P` has the value `y` at a point `z`
  (`Singularity.Polydisc.HasValueAt`) when the finite partial sums of `∑_u a_u z^u` converge to
  `y` for `w`. The value is unique. The sup norm on the closed unit polydisc is
  `Singularity.Polydisc.unitNorm`, and a family of series is a unit polydisc automorphism
  (`Singularity.Polydisc.IsUnitPolydiscAutomorphism`) when its coefficients have absolute value at
  most `1`, its constant terms lie in the open unit disc and its linear part has a unit
  determinant.
* Big extensions. A big isometric extension of `(P, w)` (`Singularity.Hull.BigIsometricExtension`)
  is a large valued field `(Q, w')` over `k` with an isometric `k`-embedding `i : P → Q`. Points
  of polydiscs over `P` are taken in such extensions.
* Isometries. An automorphism `g` of `Q` is an isometry fixing a set `S` when it preserves
  absolute values and fixes `S` pointwise (`Singularity.Hull.IsIsometryFixing`). It is trivial on
  the graded ring when `|g(a) - a| < |a|` for every `a ≠ 0` (`Singularity.Hull.IsTrivialOnGraded`).
* Polydisc hulls. A polydisc hull of the subfield `M` over `B₀` (`Singularity.Hull.PolydiscHull`)
  expands every `h ∈ M` as a restricted series `ex(h)` in `m` variables with constant term `η(h)`
  and smaller other coefficients, constant on `B₀`, whose span contains the variables. Every
  point `z` of the closed unit polydisc of a big extension is the image of `η` under an
  automorphism trivial on the graded ring, which also preserves the sup norms of the
  combinations of the `ex(h)`. Isometries fixing `η(M)` preserve these sup norms.
* Tangent settings. `Singularity.Hull.TangentSetting p η n n' j` holds the tangent data at a
  level `j`: a perfect subfield `P₀` of `P` onto all values, a spherically complete field `K'`
  with an orthonormal `p`-basis `u_0, ..., u_{j-1}`, a closed small field `KK` containing `η(K)`
  with an orthonormal `p`-basis `ε` of length `n + n'`, Taylor maps `KK → P[[X]]` in `n + n'`
  variables, an expansion `Φ` of `K` and the Taylor series of the base coordinates `u_i`.
  The base series preserve sup norms, reach every point of the open unit polydisc, and
  isometries fixing `η(K)` act on them by unit polydisc automorphisms.
* Hull settings. `Singularity.Hull.HullSetting p η n n' j m` adds a polydisc hull of `K` over
  `B₀` in `m` variables and the cartesian square: a map from the tangent polydisc to the hull
  polydisc that sends the Taylor series of `η(h)` to the hull series of `h` and the base series
  to `0`.
* `Singularity.Hull.TangentSetting.OrthonormalPreserved T`: an orthonormal family of the closure
  of `K'[η(K)]` stays orthonormal over bounded series in the base variables.
* `Singularity.Hull.HullSetting.HasCountableHullParametrization T`: up to countably many
  choices and automorphisms trivial on the graded ring, every embedding within a fixed relative
  distance of `η` and equal to `η` on `B₀` is a point of the hull.
* Orthonormal flag frames. An orthonormal flag frame of a tangent setting
  (`Singularity.Hull.OrthonormalFlagFrame T`) is a lower triangular matrix `A` over `K'` with
  diagonal in `P₀`, together with elements `h_l ∈ K` with `h_0 = 1`, such that the vectors
  `x_a = ∑_l A_{al} η(h_l)` are orthonormal over `K'`. They present the closure of `K'[η(K)]` as
  restricted series in the `x_a` with coefficients in `K'`, and the relations of the `x_a` are
  generated, modulo the maximal ideal, by relations of bounded degree.

## Main definitions

* `Singularity.Polydisc.HasValueAt`, `Singularity.Polydisc.unitNorm` and
  `Singularity.Polydisc.IsUnitPolydiscAutomorphism`.
* `Singularity.Hull.BigIsometricExtension k w`.
* `Singularity.Hull.IsIsometryFixing`, `Singularity.Hull.IsTrivialOnGraded` and
  `Singularity.Hull.IsCloseTo`.
* `Singularity.Hull.PolydiscHull w η M B₀ m`.
* `Singularity.Hull.TangentSetting p w η n n' j` and
  `Singularity.Hull.TangentSetting.OrthonormalPreserved`.
* `Singularity.Hull.HullSetting p w η n n' j m` and
  `Singularity.Hull.HullSetting.HasCountableHullParametrization`.
* `Singularity.Hull.OrthonormalFlagFrame T`.

## Main results

* `Singularity.Polydisc.HasValueAt.unique` and `Singularity.Polydisc.hasValueAt_C`: values are
  unique, and a constant has its own value.
* `Singularity.Hull.BigIsometricExtension.self`: a large valued field is a big extension of
  itself.
* `Singularity.Hull.PolydiscHull.valuation_coeff_le`: every coefficient of `ex(h)` has absolute
  value at most `|η(h)|`.
* `Singularity.Hull.TangentSetting.constantCoeff_base` and
  `Singularity.Hull.TangentSetting.valuation_u`: the base series have constant term `0`, and the
  members of the orthonormal `p`-basis of `K'` have absolute value `1`.
* `Singularity.Hull.OrthonormalFlagFrame.valuation_vec`: the vectors of an orthonormal flag frame
  have absolute value `1`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal Cardinal

universe u

noncomputable section

namespace Singularity

namespace Polydisc

section Value

variable {P σ : Type*} [Field P] (w : Valuation P ℝ≥0)

/-- The series `f` has the value `y` at the point `z` for the absolute value `w`: the sums of the
terms `a_u z^u` over finite sets of exponents converge to `y`. For every `ε > 0` there is a finite
set `S` of exponents such that every finite `T ⊇ S` gives a sum within `ε` of `y`. -/
def HasValueAt (z : σ → P) (f : MvPowerSeries σ P) (y : P) : Prop :=
  ∀ ε : ℝ≥0, 0 < ε → ∃ S : Finset (σ →₀ ℕ), ∀ T : Finset (σ →₀ ℕ), S ⊆ T →
    w (y - ∑ u ∈ T, coeff u f * u.prod fun i e => z i ^ e) < ε

/-- The sup norm of a series on the closed unit polydisc for the absolute value `w`. -/
def unitNorm (f : MvPowerSeries σ P) : ℝ :=
  gaussNorm (seminormOfValuation w (RingHom.id P)) 1 f

/-- The series `f` is bounded on the closed unit polydisc for the absolute value `w`. -/
def IsUnitBounded (f : MvPowerSeries σ P) : Prop :=
  IsGaussBounded (seminormOfValuation w (RingHom.id P)) 1 f

/-- The series `f` is restricted on the closed unit polydisc for the absolute value `w`: its
coefficients tend to `0`. -/
def IsUnitRestricted (f : MvPowerSeries σ P) : Prop :=
  IsGaussRestricted (seminormOfValuation w (RingHom.id P)) 1 f

/-- The family `τ` of series in the variables `ι` is an automorphism of the closed unit polydisc:
every coefficient has absolute value at most `1`, every constant term lies in the open unit disc,
and the determinant of the linear part has absolute value `1`. -/
def IsUnitPolydiscAutomorphism {ι : Type*} [Fintype ι] [DecidableEq ι]
    (τ : ι → MvPowerSeries ι P) : Prop :=
  (∀ a u, w (coeff u (τ a)) ≤ 1) ∧ (∀ a, w (constantCoeff (τ a)) < 1) ∧
    w (Matrix.det (Matrix.of fun a b => coeff (Finsupp.single b 1) (τ a))) = 1

/-- The closure of a set `S` for the absolute value `w`: the points approximated by `S` to within
every `ε > 0`. -/
def valuedClosure (S : Set P) : Set P :=
  {x | ∀ ε : ℝ≥0, 0 < ε → ∃ y ∈ S, w (x - y) < ε}

/-- The set `S` is closed for the absolute value `w`. -/
def IsValuedClosed (S : Set P) : Prop :=
  valuedClosure w S ⊆ S

variable {w}

theorem subset_valuedClosure (S : Set P) : S ⊆ valuedClosure w S := fun x hx ε hε =>
  ⟨x, hx, by simpa using hε⟩

/-- The value of a series at a point is unique. -/
theorem HasValueAt.unique {z : σ → P} {f : MvPowerSeries σ P} {y y' : P}
    (h : HasValueAt w z f y) (h' : HasValueAt w z f y') : y = y' := by
  classical
  by_contra hne
  have hpos : 0 < w (y - y') := by
    rw [pos_iff_ne_zero, Ne, Valuation.zero_iff, sub_eq_zero]
    exact hne
  obtain ⟨S, hS⟩ := h _ hpos
  obtain ⟨S', hS'⟩ := h' _ hpos
  set s := ∑ u ∈ S ∪ S', coeff u f * u.prod fun i e => z i ^ e
  have h1 := hS (S ∪ S') Finset.subset_union_left
  have h2 := hS' (S ∪ S') Finset.subset_union_right
  have : y - y' = (y - s) - (y' - s) := by ring
  have h3 := w.map_sub (y - s) (y' - s)
  rw [← this] at h3
  exact absurd (h3.trans_lt (max_lt h1 h2)) (lt_irrefl _)

/-- A constant series has its constant as value at every point. -/
theorem hasValueAt_C (z : σ → P) (c : P) : HasValueAt w z (C c : MvPowerSeries σ P) c := by
  classical
  intro ε hε
  refine ⟨{0}, fun T hT => ?_⟩
  have hsum : ∑ u ∈ T, coeff u (C c : MvPowerSeries σ P) * (u.prod fun i e => z i ^ e) = c := by
    rw [Finset.sum_eq_single_of_mem 0 (hT (Finset.mem_singleton_self 0))]
    · simp
    · intro u _ hu
      simp [coeff_C, hu]
  rw [hsum, sub_self, map_zero]
  exact hε

end Value

end Polydisc

namespace Hull

open Polydisc

section Extension

/-- A big isometric extension of the valued field `(P, w)` over `k`: a large valued field
`(Q, w')` over `k` (`Singularity.IsLargeValuedField`) in the universe of `P`, with an isometric
`k`-embedding `i : P → Q`. -/
structure BigIsometricExtension (k : Type u) {P : Type u} [Field k] [Field P] [Algebra k P]
    (w : Valuation P ℝ≥0) where
  /-- The extension field. -/
  Q : Type u
  [instField : Field Q]
  [instAlgebra : Algebra k Q]
  /-- The absolute value of the extension. -/
  val : Valuation Q ℝ≥0
  isLarge : IsLargeValuedField k val
  /-- The embedding of `P`. -/
  i : P →ₐ[k] Q
  val_i : ∀ x, val (i x) = w x

attribute [instance] BigIsometricExtension.instField BigIsometricExtension.instAlgebra

variable {k P : Type u} [Field k] [Field P] [Algebra k P] {w : Valuation P ℝ≥0}

/-- A large valued field is a big isometric extension of itself. -/
def BigIsometricExtension.self (h : IsLargeValuedField k w) : BigIsometricExtension k w where
  Q := P
  val := w
  isLarge := h
  i := AlgHom.id k P
  val_i _ := rfl

end Extension

section Isometry

variable {k Q F : Type*} [Field k] [Field Q] [Algebra k Q] (w : Valuation Q ℝ≥0)

/-- The automorphism `g` of `Q` is an isometry fixing the set `S`: it preserves absolute values
and fixes every point of `S`. -/
def IsIsometryFixing (S : Set Q) (g : Q ≃ₐ[k] Q) : Prop :=
  (∀ x, w (g x) = w x) ∧ ∀ x ∈ S, g x = x

/-- The automorphism `g` of `Q` is trivial on the graded ring: `|g(a) - a| < |a|` for every
`a ≠ 0`. -/
def IsTrivialOnGraded (g : Q ≃ₐ[k] Q) : Prop :=
  ∀ a : Q, a ≠ 0 → w (g a - a) < w a

/-- The map `φ'` is close to `φ`: there is `c < 1` with `|φ'(h) - φ(h)| ≤ c |φ(h)|` for every
`h`. -/
def IsCloseTo (φ φ' : F → Q) : Prop :=
  ∃ c : ℝ≥0, c < 1 ∧ ∀ h, w (φ' h - φ h) ≤ c * w (φ h)

variable {w}

theorem isIsometryFixing_refl (S : Set Q) : IsIsometryFixing (k := k) w S (AlgEquiv.refl) :=
  ⟨fun _ => rfl, fun _ _ => rfl⟩

theorem isTrivialOnGraded_refl : IsTrivialOnGraded (k := k) w AlgEquiv.refl := fun a ha => by
  simp only [AlgEquiv.coe_refl, id_eq, sub_self, map_zero]
  exact pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 ha)

end Isometry

section Hull

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P]
  (w : Valuation P ℝ≥0)

/-- A polydisc hull of the subfield `M` of `K` over the subfield `B₀`, in `m` variables, for the
embedding `η : K → P`.

* `ex : M → P[[X_0, ..., X_{m-1}]]` is a `k`-algebra map into restricted series, with constant
  terms `η(h)` and every other coefficient of `ex(h)`, `h ≠ 0`, of absolute value less than
  `|η(h)|`.
* `ex(h)` is the constant `η(h)` for `h ∈ B₀`, and the variables lie in the span of the `ex(h)`.
* Homogeneity: for every big extension `Q` and every point `z` of the closed unit polydisc of
  `Q`, there is an automorphism `g` of `Q` over `k`, trivial on the graded ring, with
  `g(η(h)) = ex(h)(z)` for all `h`, which preserves the sup norm of every combination
  `∑_s c_s ex(h_s)` when it is applied to the coefficients `c_s`.
* Every isometry of `Q` fixing `η(M)` preserves these sup norms. -/
structure PolydiscHull (η : K →ₐ[k] P) (M B₀ : IntermediateField k K) (m : ℕ) where
  /-- The expansion of the elements of `M`. -/
  ex : M →ₐ[k] MvPowerSeries (Fin m) P
  isUnitRestricted : ∀ h, IsUnitRestricted w (ex h)
  constantCoeff_ex : ∀ h, constantCoeff (ex h) = η h
  valuation_coeff_lt : ∀ h : M, h ≠ 0 → ∀ u, u ≠ 0 → w (coeff u (ex h)) < w (η h)
  ex_of_mem : ∀ h : M, (h : K) ∈ B₀ → ex h = C (η h)
  X_mem_span : ∀ l, (X l : MvPowerSeries (Fin m) P) ∈ Submodule.span P (Set.range ex)
  exists_equiv : ∀ (E : BigIsometricExtension k w) (z : Fin m → E.Q), (∀ l, E.val (z l) ≤ 1) →
    ∃ g : E.Q ≃ₐ[k] E.Q, IsTrivialOnGraded E.val g ∧
      (∀ h : M, HasValueAt E.val z (MvPowerSeries.map (E.i : P →+* E.Q) (ex h)) (g (E.i (η h)))) ∧
      ∀ (r : ℕ) (c : Fin r → E.Q) (h : Fin r → M),
        unitNorm E.val (∑ s, g (c s) • MvPowerSeries.map (E.i : P →+* E.Q) (ex (h s))) =
          unitNorm E.val (∑ s, c s • MvPowerSeries.map (E.i : P →+* E.Q) (ex (h s)))
  unitNorm_invariant : ∀ (E : BigIsometricExtension k w) (g : E.Q ≃ₐ[k] E.Q),
    IsIsometryFixing E.val (Set.range fun h : M => E.i (η h)) g →
      ∀ (r : ℕ) (c : Fin r → E.Q) (h : Fin r → M),
        unitNorm E.val (∑ s, g (c s) • MvPowerSeries.map (E.i : P →+* E.Q) (ex (h s))) =
          unitNorm E.val (∑ s, c s • MvPowerSeries.map (E.i : P →+* E.Q) (ex (h s)))

variable {w}

/-- Every coefficient of `ex(h)` has absolute value at most `|η(h)|`. -/
theorem PolydiscHull.valuation_coeff_le {η : K →ₐ[k] P} {M B₀ : IntermediateField k K} {m : ℕ}
    (H : PolydiscHull w η M B₀ m) (h : M) (u : Fin m →₀ ℕ) :
    w (coeff u (H.ex h)) ≤ w (η h) := by
  by_cases hu : u = 0
  · rw [hu, coeff_zero_eq_constantCoeff_apply, H.constantCoeff_ex]
  by_cases hh : h = 0
  · simp [hh]
  exact (H.valuation_coeff_lt h hh u hu).le

end Hull

section Tangent

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P]
  (p : ℕ) [ExpChar P p] (w : Valuation P ℝ≥0)

/-- A set of `P` is small when it has fewer elements than the residue field of `(P, w)`, and the
residue field is uncountable. -/
def IsSmallSet (S : Set P) : Prop :=
  #S < #(IsLocalRing.ResidueField w.valuationSubring) ∧
    ℵ₀ < #(IsLocalRing.ResidueField w.valuationSubring)

/-- The tangent data at level `j` of the descent, for the embedding `η : K → P`, with `n` base
directions and `n'` further directions of the tangent polydisc.

* Fields. `B₀` is a subfield of `K` over `k`. `P₀ ⊆ K' ⊆ KK` are subfields of `P`: `P₀` contains
  `k`, is perfect and has every value; `K'` contains `η(B₀)` and is spherically complete; `KK`
  contains `η(K)`, is closed and small (`Singularity.Hull.IsSmallSet`).
* Bases. `u_0, ..., u_{j-1}` is an orthonormal `p`-basis of `K'`, and `ε` is an orthonormal
  `p`-basis of `KK` of length `n + n'`.
* Taylor maps. `taylor : KK → P[[X]]` in the `n + n'` variables is a ring map with constant terms
  the identity, coefficients bounded by the absolute value, and `taylor(ε_m) = ε_m + X_m`. On
  `η(K)` it is the expansion of a map `Φ` of `K` in the first `n` variables, with constant terms
  `η` and coefficients bounded by `|η(h)|`.
* Base series. `base i = taylor(u_i) - u_i`. Substituting them into a bounded series in `j`
  variables preserves its sup norm, and their values reach every point of the open unit polydisc
  of a big extension at a point of the open unit polydisc.
* Action. An isometry `g` of a big extension fixing `η(K)` is undone on the Taylor series of
  `η(K)` by a unit polydisc automorphism `τ` of the tangent polydisc with `τ(0) = 0`, and acts
  on the base series by a unit polydisc automorphism `σ` of the base polydisc with `σ(0) = 0`.
* Approximation. Every `h ≠ 0` of `K` is approximated, to within less than `|η(h)|`, by sums
  `∑_s b_s a_s^(p^N)` with `b_s ∈ B₀` and terms of absolute value at most `|η(h)|`.
* Residues. A root, of absolute value at most `1`, of an integral polynomial over `K'` that is
  simple modulo the maximal ideal and lies in `K'(η(K))` is congruent to an element of `K'`. -/
structure TangentSetting (η : K →ₐ[k] P) (n n' j : ℕ) where
  /-- The subfield of `K` that the hull treats as constants. -/
  B₀ : IntermediateField k K
  /-- A perfect subfield of `P` onto all values. -/
  P₀ : Subfield P
  /-- The field of the base. -/
  K' : Subfield P
  /-- The field of the tangent polydisc. -/
  KK : Subfield P
  algebraMap_mem : ∀ c : k, algebraMap k P c ∈ P₀
  exists_pow_eq : ∀ x ∈ P₀, ∃ y ∈ P₀, y ^ p = x
  exists_valuation_eq : ∀ r : ℝ≥0, ∃ x ∈ P₀, w x = r
  P₀_le : P₀ ≤ K'
  K'_le : K' ≤ KK
  map_mem_K' : ∀ h ∈ B₀, η h ∈ K'
  map_mem_KK : ∀ h, η h ∈ KK
  isSphericallyComplete : IsSphericallyComplete (w.comap K'.subtype)
  isValuedClosed : IsValuedClosed w (KK : Set P)
  isSmallSet : IsSmallSet w (KK : Set P)
  /-- The orthonormal `p`-basis of `K'`. -/
  u : Fin j → K'
  isOrthonormalPBasis_u : IsOrthonormalPBasis p (w.comap K'.subtype) u
  /-- The orthonormal `p`-basis of `KK`. -/
  ε : Fin n ⊕ Fin n' → KK
  isOrthonormalPBasis_ε : IsOrthonormalPBasis p (w.comap KK.subtype) ε
  /-- The Taylor map of the tangent polydisc. -/
  taylor : KK →+* MvPowerSeries (Fin n ⊕ Fin n') P
  constantCoeff_taylor : ∀ x, constantCoeff (taylor x) = x
  taylor_ε : ∀ m, taylor (ε m) = C (ε m : P) + X m
  valuation_coeff_taylor_le : ∀ x u, w (coeff u (taylor x)) ≤ w x
  /-- The expansion of `K` in the first `n` tangent variables. -/
  Φ : K →ₐ[k] MvPowerSeries (Fin n) P
  constantCoeff_Φ : ∀ h, constantCoeff (Φ h) = η h
  valuation_coeff_Φ_le : ∀ h u, w (coeff u (Φ h)) ≤ w (η h)
  taylor_map : ∀ h, taylor ⟨η h, map_mem_KK h⟩ = subst (fun m => X (Sum.inl m)) (Φ h)
  /-- The Taylor series of the base coordinates, without their constant terms. -/
  base : Fin j → MvPowerSeries (Fin n ⊕ Fin n') P
  base_eq : ∀ i, base i = taylor ⟨u i, K'_le (u i).2⟩ - C (u i : P)
  unitNorm_subst_base : ∀ g : MvPowerSeries (Fin j) P, IsUnitBounded w g →
    unitNorm w (subst base g) = unitNorm w g
  exists_hasValueAt_base : ∀ (E : BigIsometricExtension k w) (z : Fin j → E.Q),
    (∀ i, E.val (z i) < 1) → ∃ a : Fin n ⊕ Fin n' → E.Q, (∀ m, E.val (a m) < 1) ∧
      ∀ i, HasValueAt E.val a (MvPowerSeries.map (E.i : P →+* E.Q) (base i)) (z i)
  exists_automorphism : ∀ (E : BigIsometricExtension k w) (g : E.Q ≃ₐ[k] E.Q),
    IsIsometryFixing E.val (Set.range fun h => E.i (η h)) g →
    ∃ (τ : Fin n ⊕ Fin n' → MvPowerSeries (Fin n ⊕ Fin n') E.Q)
      (σ : Fin j → MvPowerSeries (Fin j) E.Q),
      IsUnitPolydiscAutomorphism E.val τ ∧ (∀ m, constantCoeff (τ m) = 0) ∧
      IsUnitPolydiscAutomorphism E.val σ ∧ (∀ i, constantCoeff (σ i) = 0) ∧
      (∀ h, subst τ (MvPowerSeries.map ((g : E.Q →+* E.Q).comp (E.i : P →+* E.Q))
          (taylor ⟨η h, map_mem_KK h⟩)) =
        MvPowerSeries.map (E.i : P →+* E.Q) (taylor ⟨η h, map_mem_KK h⟩)) ∧
      ∀ i, subst τ (MvPowerSeries.map ((g : E.Q →+* E.Q).comp (E.i : P →+* E.Q)) (base i)) =
        subst (fun i' => MvPowerSeries.map (E.i : P →+* E.Q) (base i')) (σ i)
  exists_approx : ∀ (h : K) (N : ℕ), h ≠ 0 → ∃ (r : ℕ) (b a : Fin r → K), (∀ s, b s ∈ B₀) ∧
    (∀ s, w (η (b s * a s ^ p ^ N)) ≤ w (η h)) ∧
      w (η (h - ∑ s, b s * a s ^ p ^ N)) < w (η h)
  exists_sub_lt_one : ∀ x ∈ K' ⊔ η.fieldRange.toSubfield, ∀ g : Polynomial P,
    (∀ i, g.coeff i ∈ K' ∧ w (g.coeff i) ≤ 1) → w x ≤ 1 → w (g.eval x) < 1 →
      w (g.derivative.eval x) = 1 → ∃ c ∈ K', w (x - c) < 1

namespace TangentSetting

variable {p w} {η : K →ₐ[k] P} {n n' j : ℕ} (T : TangentSetting p w η n n' j)

/-- The closure of the ring generated by `K'` and `η(K)`. -/
def adjoinClosure : Set P :=
  valuedClosure w (Subring.closure ((T.K' : Set P) ∪ Set.range η))

/-- The base series have constant term `0`. -/
theorem constantCoeff_base (i : Fin j) : constantCoeff (T.base i) = 0 := by
  rw [T.base_eq, map_sub, T.constantCoeff_taylor, constantCoeff_C, sub_self]

/-- The members of the orthonormal `p`-basis of `K'` have absolute value `1`. -/
theorem valuation_u (i : Fin j) : w (T.u i : P) = 1 :=
  T.isOrthonormalPBasis_u.2 i

/-- Orthonormality is preserved over the base: if `y_1, ..., y_r` in the closure of `K'[η(K)]`
have absolute value at most `1` and are orthonormal over `K'`, then for every big extension `Q`
and bounded series `c_b` in the `j` base variables over `Q`, the sup norm of
`∑_b c_b(base) taylor(y_b)` is at least the sup norm of each `c_b`. -/
def OrthonormalPreserved : Prop :=
  ∀ (r : ℕ) (y : Fin r → T.KK), (∀ s, (y s : P) ∈ T.adjoinClosure ∧ w (y s) ≤ 1) →
    (∀ c : Fin r → P, (∀ s, c s ∈ T.K') → ∀ s, w (c s) ≤ w (∑ b, c b * y b)) →
    ∀ (E : BigIsometricExtension k w) (c : Fin r → MvPowerSeries (Fin j) E.Q),
      (∀ s, IsUnitBounded E.val (c s)) → ∀ s, unitNorm E.val (c s) ≤
        unitNorm E.val (∑ b, subst (fun i => MvPowerSeries.map (E.i : P →+* E.Q) (T.base i))
          (c b) * MvPowerSeries.map (E.i : P →+* E.Q) (T.taylor (y b)))

end TangentSetting

/-- A hull setting: tangent data at level `j` together with a polydisc hull of `K` over `B₀` in
`m` variables and the cartesian square relating them.

* `P` is large, `n = trdeg_k K`, and `K` is separable over `B₀(y_0, ..., y_{m-1})` for
  algebraically independent `y_l` over `B₀`, so `trdeg_{B₀} K ≤ m`.
* `H` is a polydisc hull of `K` over `B₀` in `m` variables.
* `lift` sends the tangent variables to series in the `m` hull variables, with coefficients of
  absolute value at most `1` and constant term `0`. Substitution along `lift` sends the Taylor
  series of `η(h)` to `ex(h)` and the base series to `0`.
* Some combinations `y_l` over `P` of the nonconstant parts `ex(h) - η(h)`, with coefficients of
  absolute value at most `1`, are independent on the unit polydisc: each coefficient of a
  polynomial `G` is bounded by the sup norm of `G(y)`. The constant parts are left out: the
  combinations `∑_s c_s ex(h_s)` with `c_s ∈ K'` are `subst lift (taylor z)` for
  `z = ∑_s c_s η(h_s)`, whose nonconstant coefficients may all be below `|z|`, and then
  `G = X_0 - z_0` breaks the bound. Without constant parts the `y_l` have constant term `0`, so
  scalars from all of `P` are allowed: a hull that is not contracted gets its combinations from
  virtual coordinates of the next level, whose scalars lie in `P`. -/
structure HullSetting (η : K →ₐ[k] P) (n n' j m : ℕ) extends TangentSetting p w η n n' j where
  isLarge : IsLargeValuedField k w
  trdeg_le : Algebra.trdeg B₀ K ≤ m
  natCast_eq_trdeg : (n : Cardinal.{u}) = Algebra.trdeg k K
  exists_isSeparable : ∃ y : Fin m → K, AlgebraicIndependent B₀ y ∧
    Algebra.IsSeparable (IntermediateField.adjoin B₀ (Set.range y)) K
  /-- The polydisc hull of `K` over `B₀`. -/
  H : PolydiscHull w η ⊤ B₀ m
  /-- The map from the tangent polydisc to the hull polydisc. -/
  lift : Fin n ⊕ Fin n' → MvPowerSeries (Fin m) P
  valuation_coeff_lift_le : ∀ a u, w (coeff u (lift a)) ≤ 1
  constantCoeff_lift : ∀ a, constantCoeff (lift a) = 0
  subst_lift_taylor : ∀ h : K, subst lift (taylor ⟨η h, map_mem_KK h⟩) = H.ex ⟨h, trivial⟩
  subst_lift_base : ∀ i, subst lift (base i) = (0 : MvPowerSeries (Fin m) P)
  exists_independent : ∃ y : Fin m → MvPowerSeries (Fin m) P,
    (∀ l, y l ∈ Submodule.span P
        (Set.range fun h : (⊤ : IntermediateField k K) => H.ex h - C (η h)) ∧
      ∀ u, w (coeff u (y l)) ≤ 1) ∧
      ∀ (G : MvPolynomial (Fin m) P) (u : Fin m →₀ ℕ),
        (w (G.coeff u) : ℝ) ≤ unitNorm w (MvPolynomial.aeval y G)

namespace HullSetting

variable {p w} {η : K →ₐ[k] P} {n n' j m : ℕ}

/-- Countable hull parametrization: there is a radius `c > 0` such that for every big extension
`Q` there is a countable set `S` of embeddings `K → Q` such that every embedding `φ` within relative
distance `c` of `η`, `|φ(h) - η(h)| ≤ c |η(h)|` for every `h`, and equal to `η` on `B₀` is, after
an automorphism `g` of `Q` trivial on the graded ring with `g ∘ η ∈ S`, a point `z` of the open unit
polydisc of the hull: `φ(h) = g(ex(h)(z))`.

The radius is not asked to be every `c < 1`. For `K = k(x)` with `B₀ = k` and a one variable hull
of `x`, the form with every `c < 1` fails: an embedding `φ` with `|φ(x) - η(x)|` close to `|η(x)|`
need not be a point of the open unit polydisc of the hull. That example lies outside the level
setting, since with `B₀ = k` the field `exists_approx` of `TangentSetting` fails for `k(x)`. Inside
the level setting the open question is a weaker covering statement on good points only: up to
countably many base translates, an embedding within relative distance `c < 1` of `η`, once
untwisted to fix `K'`, moves each frame vector by less than `1`. -/
def HasCountableHullParametrization (T : HullSetting p w η n n' j m) : Prop :=
  ∃ c : ℝ≥0, 0 < c ∧ ∀ E : BigIsometricExtension k w, ∃ S : Set (K →ₐ[k] E.Q), S.Countable ∧
    ∀ φ : K →ₐ[k] E.Q, (∀ h, E.val (φ h - E.i (η h)) ≤ c * E.val (E.i (η h))) →
      (∀ h ∈ T.B₀, φ h = E.i (η h)) → ∃ φ' ∈ S, ∃ g : E.Q ≃ₐ[k] E.Q,
        IsTrivialOnGraded E.val g ∧ (∀ h, g (E.i (η h)) = φ' h) ∧
          ∃ z : Fin m → E.Q, (∀ l, E.val (z l) < 1) ∧ ∀ h : K, ∃ y : E.Q,
            HasValueAt E.val z (MvPowerSeries.map (E.i : P →+* E.Q) (T.H.ex ⟨h, trivial⟩)) y ∧
              φ h = g y

end HullSetting

/-- The vectors `x_a = ∑_l A_{al} η(h_l)` of a flag frame. -/
def flagVec {M : ℕ} (A : Matrix (Fin M) (Fin M) P) (η : K →ₐ[k] P) (h : Fin M → K) :
    Fin M → P :=
  fun a => ∑ l, A a l * η (h l)

variable {p w} in
/-- An orthonormal flag frame of the tangent setting `T`.

* `A` is a lower triangular `M × M` matrix over `K'` whose diagonal entries are nonzero and lie
  in `P₀`, and `h_0, ..., h_{M-1} ∈ K` with `h_0 = 1`.
* The vectors `x_a = ∑_l A_{al} η(h_l)` (`Singularity.Hull.flagVec`) have absolute value at most
  `1` and are orthonormal over `K'`: `|∑_b c_b x_b| ≥ |c_a|` for `c_b ∈ K'`.
* Every `y` in the closure of `K'[η(K)]` is the value at `x` of a restricted series with
  coefficients in `K'` of absolute value at most `|y|`.
* Every `g ∈ K` has a nonzero multiplier `b ∈ K` with `η(b)` and `η(g b)` in `K'[η(h_0), ...]`.
* Relations: every polynomial `G` with integral coefficients in `K'` and `|G(x)| < 1` is
  congruent, coefficientwise modulo the maximal ideal, to a combination `∑_s H_s R_s` of
  integral relations `R_s` of `x` over `K'` of degree at most `N`. -/
structure OrthonormalFlagFrame {η : K →ₐ[k] P} {n n' j : ℕ} (T : TangentSetting p w η n n' j) where
  /-- The size of the frame. -/
  M : ℕ
  /-- The elements of `K` of the frame. -/
  h : Fin M → K
  /-- The triangular matrix of the frame. -/
  A : Matrix (Fin M) (Fin M) P
  A_mem : ∀ a l, A a l ∈ T.K'
  diag_mem : ∀ a, A a a ∈ T.P₀
  diag_ne_zero : ∀ a, A a a ≠ 0
  lower : ∀ a l, a < l → A a l = 0
  exists_eq_one : ∃ a : Fin M, (a : ℕ) = 0 ∧ h a = 1
  valuation_le_one : ∀ a, w (flagVec A η h a) ≤ 1
  orthonormal : ∀ c : Fin M → P, (∀ a, c a ∈ T.K') → ∀ a,
    w (c a) ≤ w (∑ b, c b * flagVec A η h b)
  exists_series : ∀ y ∈ T.adjoinClosure, ∃ c : MvPowerSeries (Fin M) P, IsUnitRestricted w c ∧
    (∀ u, coeff u c ∈ T.K' ∧ w (coeff u c) ≤ w y) ∧ HasValueAt w (flagVec A η h) c y
  exists_mul_mem : ∀ g : K, ∃ b : K, b ≠ 0 ∧
    η b ∈ Subring.closure ((T.K' : Set P) ∪ Set.range fun l => η (h l)) ∧
      η (g * b) ∈ Subring.closure ((T.K' : Set P) ∪ Set.range fun l => η (h l))
  /-- The degree bound of the relations. -/
  N : ℕ
  exists_relations : ∀ G : MvPolynomial (Fin M) P, (∀ u, G.coeff u ∈ T.K' ∧ w (G.coeff u) ≤ 1) →
    w (MvPolynomial.eval (flagVec A η h) G) < 1 →
      ∃ (r : ℕ) (R H : Fin r → MvPolynomial (Fin M) P),
        (∀ s u, (R s).coeff u ∈ T.K' ∧ w ((R s).coeff u) ≤ 1 ∧
          (H s).coeff u ∈ T.K' ∧ w ((H s).coeff u) ≤ 1) ∧
        (∀ s, (R s).totalDegree ≤ N ∧ MvPolynomial.eval (flagVec A η h) (R s) = 0) ∧
          ∀ u, w ((G - ∑ s, H s * R s).coeff u) < 1

namespace OrthonormalFlagFrame

variable {p w} {η : K →ₐ[k] P} {n n' j : ℕ} {T : TangentSetting p w η n n' j}

/-- The vectors of an orthonormal flag frame have absolute value `1`. -/
theorem valuation_vec (F : OrthonormalFlagFrame T) (a : Fin F.M) :
    w (flagVec F.A η F.h a) = 1 := by
  classical
  refine le_antisymm (F.valuation_le_one a) ?_
  have h1 := F.orthonormal (Pi.single a 1) (fun b => ?_) a
  · simpa [Pi.single_apply] using h1
  · by_cases hb : b = a
    · subst hb
      simp
    · simp [hb]

end OrthonormalFlagFrame

end Tangent

end Hull

end Singularity
