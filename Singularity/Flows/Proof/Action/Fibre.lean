/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.PowerSeries.Expand
import Singularity.Flows.Proof.Level

/-!
# Curve settings, restricted series lifts and the arc of a lift

This file is part 1 of item F37 of the plan for Statement F (issue #1434). Item F37 shows that a
valued curve setting of a function field `K` over `k` gives a pre-arc with large residue field.
The proof takes the existence of restricted series lifts
(`Singularity.Arc.ExistsRestrictedSeriesLift`, item F37L) as a hypothesis. This part gives the
definitions, and builds the arc of a lift. All statements about absolute values are written with
a real valuation `w` of a field `P`.

* Affinoid curves. A subring `A` of `P` has an affinoid presentation over a subfield `K'`
  (`Singularity.Arc.IsAffinoidPresentation`) when it is closed, contains `K'`, and every `y ∈ A`
  is the value at finitely many generators of absolute value at most `1` of a restricted series
  with coefficients in `K'` of absolute value at most `|y|`.
* Lifts of actions. A family `D_m : A → A` is a lift of an action of the additive group on the
  reduction of `A` (`Singularity.Arc.IsLiftOfGaAction`) when it is a Hasse-Schmidt derivation
  with iterates up to errors of absolute value less than `1` on the unit ball, trivial on `K'`
  modulo the maximal ideal and not trivial on `A`.
* Restricted series lifts. A ring map `φ : A → P[[X]]` is a restricted series lift of `D`
  (`Singularity.Arc.IsRestrictedSeriesLift`) when `φ(y)` is a restricted series with constant
  term `y`, coefficients in a closed field `N` and of absolute value at most `|y|`, its
  coefficients lift the `D_m y`, and its higher coefficients on `K'` are uniformly smaller.
* Curve settings. `Singularity.Arc.CurveSetting k p v` holds a large valued field `(P, w)`
  with an isometric embedding `η : K → P`, a perfect subfield `P₀` onto all values, a closed
  field `K'` with an orthonormal `p`-basis, a closed small field `N` with Gauss points, an
  affinoid ring `A ⊆ N` over `K'` containing `η(K)`, a lift `D` of an action on `A`, a scale
  `λ ∈ P₀` and the compatibility of the action with the isometries of `P` fixing `η(K)`.
* Arcs. An arc is a `k`-algebra map `φ : K → P[[X]]`. It is convergent of radius `Λ`
  (`Singularity.Arc.IsConvergentArc`) when `φ(g)` has constant term `η(g)`, the terms
  `|φ_m(g)| Λ^m` tend to `0` and are less than `|η(g)|` for `m > 0`. It is non-null
  (`Singularity.Arc.IsNonNullArc`) when its value at some point of the disc of radius `Λ` is not
  close to `η`, and it has the group law at a generic pair
  (`Singularity.Arc.HasGroupLawAtGenericPair`) when its values at `b + b''` are close to its
  values at `b''` moved by an isometry `g` with `g ∘ η` the values at `b`, for a pair `(b, b'')`
  in general position over `η(K)`.
* Pre-arcs. `Singularity.Arc.PreArc k p v` is a convergent, non-null arc with the group law at
  a generic pair, together with fields `η(K) ⊆ F ⊆ N` such that a Frobenius iterate of `F` lies
  in `η(K)`, an element `α` with `α^(p^e) ∈ F` near `η(K) ⊔ N^(p^a)` is as near `η(K)`, the
  coefficients lie near `η(K) ⊔ N^(p^a)`, `F` and the coefficients form a set smaller than the
  residue field, and each isometry fixing `F` moves the coefficients by a factor less than `1`.
  `Singularity.Arc.PreArcWithLargeResidueField k p v` says that a pre-arc exists.

The arc of a restricted series lift `φ₀` in a curve setting is `g ↦ φ₀(η(g))(X / λ)`
(`Singularity.Arc.CurveSetting.arc`). It is a `k`-algebra map because `φ₀` is constant on the
perfect field `P₀`: an element of `P₀` is a `p^e`-th power for every `e`, so its image is a
`p^e`-th power series for every `e`, hence constant. The arc is convergent of radius `|λ|`; the
strict bound on its coefficients comes from the approximation of a power `η(g)^(p^e)` by an
element of `K'`, on which `φ₀` has small higher coefficients.

## Main definitions

* `Singularity.Arc.IsAffinoidPresentation`, `Singularity.Arc.IsLiftOfGaAction`,
  `Singularity.Arc.IsRestrictedSeriesLift` and `Singularity.Arc.ExistsRestrictedSeriesLift p`.
* `Singularity.Arc.CurveSetting k p v`.
* `Singularity.Arc.IsConvergentArc`, `Singularity.Arc.IsNonNullArc`,
  `Singularity.Arc.HasGroupLawAtGenericPair`, `Singularity.Arc.ArcCoeffsNear` and
  `Singularity.Arc.ArcCoeffsMovedLe`.
* `Singularity.Arc.PreArc k p v` and `Singularity.Arc.PreArcWithLargeResidueField k p v`.
* `Singularity.Arc.CurveSetting.arc`: the arc of a restricted series lift.

## Main results

* `Singularity.Arc.coeff_pow_char_pow_mul`: the coefficient of index `p^n m` of `f^(p^n)` is the
  `p^n`-th power of the coefficient of index `m` of `f`.
* `Singularity.Arc.eq_C_of_forall_exists_pow`: a series that is a `p^e`-th power for every `e`
  is constant.
* `Singularity.Arc.CurveSetting.exists_lift`: a curve setting has a restricted series lift, given
  `Singularity.Arc.ExistsRestrictedSeriesLift p`.
* `Singularity.Arc.CurveSetting.lift_eq_C`: a restricted series lift is constant on `P₀`.
* `Singularity.Arc.CurveSetting.isConvergentArc_arc`: the arc of a lift is convergent of radius
  `|λ|`.
* `Singularity.Arc.CurveSetting.coeff_arc_mem`, `Singularity.Arc.CurveSetting.arcCoeffsNear_arc`
  and `Singularity.Arc.CurveSetting.isSmallSet_arc`: its coefficients lie in `N`, near
  `η(K) ⊔ N`, and form with `η(K)` a set smaller than the residue field.
* `Singularity.Arc.CurveSetting.preArcWithLargeResidueField_of_arc`: the arc of a lift is a
  pre-arc with `F = η(K)` and `a = 0` once it is non-null, has the group law at a generic pair
  and satisfies the isometry bound.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open PowerSeries NNReal Cardinal Filter Topology

universe u

noncomputable section

namespace Singularity

namespace Arc

open Polydisc Hull

section Frobenius

variable {R : Type*} [CommRing R] (p : ℕ) [ExpChar R p]

/-- The coefficient of index `p^n m` of `f^(p^n)` is the `p^n`-th power of the coefficient of
index `m` of `f`. -/
theorem coeff_pow_char_pow_mul (f : PowerSeries R) (n m : ℕ) :
    coeff (p ^ n * m) (f ^ p ^ n) = coeff m f ^ p ^ n := by
  rw [← map_iterateFrobenius_expand p (expChar_pos R p).ne' f n, coeff_map, coeff_expand_mul,
    iterateFrobenius_def]

/-- The coefficients of `f^(p^n)` vanish at the indices not divisible by `p^n`. -/
theorem coeff_pow_char_pow_of_not_dvd (f : PowerSeries R) {n i : ℕ} (h : ¬ p ^ n ∣ i) :
    coeff i (f ^ p ^ n) = 0 := by
  rw [← map_iterateFrobenius_expand p (expChar_pos R p).ne' f n, coeff_map,
    coeff_expand_of_not_dvd _ _ _ h, map_zero]

/-- A series that is a `p^e`-th power for every `e` is constant, for a prime `p`. -/
theorem eq_C_of_forall_exists_pow (hp : 1 < p) (f : PowerSeries R)
    (h : ∀ e : ℕ, ∃ g : PowerSeries R, f = g ^ p ^ e) : f = C (constantCoeff f) := by
  ext i
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp
  obtain ⟨g, rfl⟩ := h i
  rw [coeff_pow_char_pow_of_not_dvd p g (Nat.not_dvd_of_pos_of_lt hi (Nat.lt_pow_self hp)),
    coeff_C]
  simp [hi.ne']

end Frobenius

section Defs

variable {P : Type*} [Field P] (w : Valuation P ℝ≥0)

/-- The subfield `P₀` is perfect and onto all values: every element of `P₀` has a `p`-th root in
`P₀`, and every value is the absolute value of an element of `P₀`. -/
def IsPerfectFullValueGroup (p : ℕ) (P₀ : Subfield P) : Prop :=
  (∀ x ∈ P₀, ∃ y ∈ P₀, y ^ p = x) ∧ ∀ r : ℝ≥0, ∃ x ∈ P₀, w x = r

/-- The subring `A` has an affinoid presentation over the subfield `K'` with generators `a`: the
generators lie in `A` and have absolute value at most `1`, `A` is closed and contains `K'`, and
every `y ∈ A` is the value at `a` of a restricted series whose coefficients lie in `K'` and have
absolute value at most `|y|`. -/
def IsAffinoidPresentation (K' : Subfield P) (A : Subring P) {r : ℕ} (a : Fin r → P) : Prop :=
  (∀ ν, a ν ∈ A ∧ w (a ν) ≤ 1) ∧ IsValuedClosed w (A : Set P) ∧ K'.toSubring ≤ A ∧
    ∀ y ∈ A, ∃ c : MvPowerSeries (Fin r) P, IsUnitRestricted w c ∧
      (∀ I, MvPowerSeries.coeff I c ∈ K' ∧ w (MvPowerSeries.coeff I c) ≤ w y) ∧
        HasValueAt w a c y

/-- The family `D_m : A → A` lifts an action of the additive group on the reduction of `A`, trivial
on `K'`. On the unit ball, and modulo elements of absolute value less than `1`: the `D_m` preserve
the unit ball and the open unit ball, `D_0` is the identity, `D_m x` is small for large `m`, the
`D_m` are additive, satisfy the Leibniz rule and the iteration rule
`D_l D_m = binom(l + m, l) D_{l+m}`, and `D_m` is small on `K'` for `m > 0`. Some `D_m x` with
`m > 0` and `|x| ≤ 1` has absolute value `1`. -/
structure IsLiftOfGaAction (K' : Subfield P) (A : Subring P) (D : ℕ → A → A) : Prop where
  le : ∀ m (x : A), w x ≤ 1 → w (D m x) ≤ 1 ∧ (w x < 1 → w (D m x) < 1)
  zero : ∀ x, D 0 x = x
  fin : ∀ x : A, w x ≤ 1 → ∃ M, ∀ m, M < m → w (D m x) < 1
  add : ∀ m (x y : A), w x ≤ 1 → w y ≤ 1 → w ((D m (x + y) - D m x - D m y : A) : P) < 1
  mul : ∀ m (x y : A), w x ≤ 1 → w y ≤ 1 →
    w ((D m (x * y) - ∑ i ∈ Finset.range (m + 1), D i x * D (m - i) y : A) : P) < 1
  iter : ∀ l m (x : A), w x ≤ 1 →
    w ((D l (D m x) - ((l + m).choose l : A) * D (l + m) x : A) : P) < 1
  base : ∀ m (x : A), 0 < m → (x : P) ∈ K' → w x ≤ 1 → w (D m x) < 1
  ne : ∃ (m : ℕ) (x : A), 0 < m ∧ w x ≤ 1 ∧ w (D m x) = 1

/-- The point `x : A → P` of the curve is the value at `t` of the flow `D`: for every `y` of the
unit ball, `x(y)` is congruent to the partial sums `∑_{m < M} D_m(y) t^m` for large `M`, modulo
elements of absolute value less than `1`. -/
def HasResidueFlowAt {A : Subring P} (D : ℕ → A → A) (t : P) (x : A →+* P) : Prop :=
  ∀ y : A, w y ≤ 1 → ∃ M₀, ∀ M, M₀ ≤ M →
    w (x y - ∑ m ∈ Finset.range M, (D m y : P) * t ^ m) < 1

/-- The point `x : A → P` is bounded and close to the inclusion on `K'`: `|x(y)| ≤ |y|` for
every `y`, and there is `c < 1` with `|x(y) - y| ≤ c |y|` for `y ∈ K'`. -/
def IsBoundedCloseToInclusion (K' : Subfield P) (A : Subring P) (x : A →+* P) : Prop :=
  (∀ y : A, w (x y) ≤ w y) ∧ ∃ c : ℝ≥0, c < 1 ∧ ∀ y : A, (y : P) ∈ K' → w (x y - y) ≤ c * w y

/-- The series `f` is restricted with coefficients in `N` bounded by `c`: every coefficient lies
in `N` and has absolute value at most `c`, and the coefficients tend to `0`. -/
def IsRestrictedSeriesLE (N : Subfield P) (c : ℝ≥0) (f : PowerSeries P) : Prop :=
  (∀ m, coeff m f ∈ N ∧ w (coeff m f) ≤ c) ∧ Tendsto (fun m => w (coeff m f)) atTop (𝓝 0)

/-- The ring map `φ : A → P[[X]]` is a restricted series lift of `D` with coefficients in `N`:
each `φ(y)` is restricted with coefficients in `N` of absolute value at most `|y|` and has
constant term `y`, its coefficients are congruent to the `D_m y` on the unit ball, and there is
`c < 1` with `|φ_m(y)| ≤ c |y|` for `y ∈ K'` and `m > 0`. -/
def IsRestrictedSeriesLift (K' N : Subfield P) (A : Subring P) (D : ℕ → A → A)
    (φ : A →+* PowerSeries P) : Prop :=
  (∀ y : A, IsRestrictedSeriesLE w N (w y) (φ y) ∧ coeff 0 (φ y) = y) ∧
    (∀ y : A, w y ≤ 1 → ∀ m, w (coeff m (φ y) - D m y) < 1) ∧
      ∃ c : ℝ≥0, c < 1 ∧ ∀ y : A, (y : P) ∈ K' → ∀ m, 0 < m → w (coeff m (φ y)) ≤ c * w y

/-- The tensor norm condition for subfields `A ⊆ M` and `N` of `P`: a sum `∑_s x_s y_s` with
`x_s ∈ M` and `y_s ∈ N` can be rewritten, up to any factor `c > 1`, as `∑_{s'} x'_{s'} y'_{s'}`
with `y'_{s'} ∈ N` and `x'_{s'} = ∑_s a_{s s'} x_s` for coefficients `a_{s s'} ∈ A`, so that the
error terms and the new terms are bounded by `c |∑_s x_s y_s|`. -/
def HasTensorNorm (A M N : Subfield P) : Prop :=
  ∀ (r : ℕ) (x y : Fin r → P), (∀ s, x s ∈ M) → (∀ s, y s ∈ N) → ∀ c : ℝ≥0, 1 < c →
    ∃ (r' : ℕ) (y' : Fin r' → P) (a : Fin r → Fin r' → P), (∀ s, y' s ∈ N) ∧
      (∀ s s', a s s' ∈ A) ∧
      (∀ s, w (y s - ∑ s', a s s' * y' s') * w (x s) ≤ c * w (∑ s, x s * y s)) ∧
      ∀ s', w (∑ s, a s s' * x s) * w (y' s') ≤ c * w (∑ s, x s * y s)

/-- The image of the subfield `M` under the `n`-th iterate of the Frobenius map. -/
def iterateFrobeniusImage (p : ℕ) [ExpChar P p] (n : ℕ) (M : Subfield P) : Subfield P :=
  M.map (iterateFrobenius P p n)

/-- The image under the `0`-th iterate of the Frobenius map is the field itself. -/
theorem iterateFrobeniusImage_zero (p : ℕ) [ExpChar P p] (M : Subfield P) :
    iterateFrobeniusImage p 0 M = M := by
  ext x
  simp [iterateFrobeniusImage, Subfield.mem_map]

variable {k : Type*} [Field k] [Algebra k P]

/-- The set `M` has uncountable residue transcendence: there is an uncountable set `S` such that
for distinct points `z_1, ..., z_r` of `S`, every polynomial `G` with coefficients in the field
generated by `M` over `k` has `|G(z)|` at least the absolute value of each of its
coefficients. -/
def HasUncountableResidueTranscendence (M : Set P) : Prop :=
  ∃ S : Set P, ¬ S.Countable ∧ ∀ (r : ℕ) (z : Fin r → P), Function.Injective z →
    (∀ s, z s ∈ S) → ∀ G : MvPolynomial (Fin r) P,
      (∀ I, G.coeff I ∈ IntermediateField.adjoin k M) →
        ∀ I, w (G.coeff I) ≤ w (MvPolynomial.eval z G)

/-- The set `N` has Gauss points: every set `S` of cardinality at most `#N + ℵ₀` has uncountable
residue transcendence, and there is `z` with `|z| = 1` generic over `S`: every polynomial `G`
with coefficients in the field generated by `S` over `k` has `|G(z)|` at least the absolute
value of each of its coefficients. -/
def HasGaussPoints (N : Set P) : Prop :=
  ∀ S : Set P, #S ≤ #N + ℵ₀ → HasUncountableResidueTranscendence (k := k) w S ∧
    ∃ z : P, w z = 1 ∧ ∀ G : Polynomial P, (∀ i, G.coeff i ∈ IntermediateField.adjoin k S) →
      ∀ i, w (G.coeff i) ≤ w (G.eval z)

variable {K : Type*} [Field K] [Algebra k K]

end Defs

section Arcs

variable {k K P : Type*} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P]
  (w : Valuation P ℝ≥0)

/-- The series `f` in one variable has the value `y` at the point `b`. -/
def HasValueAtPoint (f : PowerSeries P) (b y : P) : Prop :=
  HasValueAt w (fun _ : Unit => b) f y

/-- The arc `φ` is convergent of radius `Λ > 0` over `η`: the constant term of `φ(g)` is `η(g)`,
the terms `|φ_m(g)| Λ^m` tend to `0`, and `|φ_m(g)| Λ^m < |η(g)|` for `g ≠ 0` and `m > 0`. -/
structure IsConvergentArc (η : K →ₐ[k] P) (φ : K →ₐ[k] PowerSeries P) (Λ : ℝ≥0) : Prop where
  pos : 0 < Λ
  const : ∀ g, coeff 0 (φ g) = η g
  conv : ∀ g, Tendsto (fun m => w (coeff m (φ g)) * Λ ^ m) atTop (𝓝 0)
  lt : ∀ g, g ≠ 0 → ∀ m, 0 < m → w (coeff m (φ g)) * Λ ^ m < w (η g)

/-- The arc `φ` is non-null: at some point `b` with `|b| ≤ Λ` its values are not close to `η`. -/
def IsNonNullArc (η : K →ₐ[k] P) (φ : K →ₐ[k] PowerSeries P) (Λ : ℝ≥0) : Prop :=
  ∃ b : P, w b ≤ Λ ∧ ∃ y : K → P, (∀ g, HasValueAtPoint w (φ g) b (y g)) ∧
    ¬ IsCloseTo w (fun g => η g) y

/-- The pair `(b, b'')` is in general position over `η(K)` at radius `Λ`: both have absolute
value `Λ`, and the absolute value of `∑_{m, l} η(a_{m l}) b^m b''^l` is at least each
`|η(a_{m l})| Λ^(m + l)`. -/
def IsGaussPair (η : K →ₐ[k] P) (Λ : ℝ≥0) (b b'' : P) : Prop :=
  w b = Λ ∧ w b'' = Λ ∧ ∀ (N : ℕ) (a : Fin N → Fin N → K) (m l : Fin N),
    w (η (a m l)) * Λ ^ ((m : ℕ) + l) ≤
      w (∑ m', ∑ l', η (a m' l') * b ^ (m' : ℕ) * b'' ^ (l' : ℕ))

/-- The arc `φ` has the group law at a generic pair: there are a pair `(b, b'')` in general
position and an isometry `g` of `P` over `k` such that `g ∘ η` is the value of `φ` at `b`, and
the values of `φ` at `b + b''` are close to the values of `φ` at `g⁻¹(b'')` moved by `g`. -/
def HasGroupLawAtGenericPair (η : K →ₐ[k] P) (φ : K →ₐ[k] PowerSeries P) (Λ : ℝ≥0) : Prop :=
  ∃ (b b'' : P) (g : P ≃ₐ[k] P) (y y'' : K → P), IsGaussPair w η Λ b b'' ∧
    (∀ x, w (g x) = w x) ∧ (∀ h, HasValueAtPoint w (φ h) b (g (η h))) ∧
    (∀ h, HasValueAtPoint w (φ h) (b + b'') (y h)) ∧
    (∀ h, HasValueAtPoint w (φ h) (g.symm b'') (y'' h)) ∧ IsCloseTo w y fun h => g (y'' h)

/-- The coefficients of the arc `φ` lie near `M`: there is `c < 1` such that each coefficient
`φ_m(g)`, `m > 0`, is within `c |η(g)| / Λ^m` of a point of `M`. -/
def ArcCoeffsNear (η : K →ₐ[k] P) (φ : K →ₐ[k] PowerSeries P) (Λ : ℝ≥0) (M : Set P) : Prop :=
  ∃ c : ℝ≥0, c < 1 ∧ ∀ g m, 0 < m → ∃ a ∈ M, w (coeff m (φ g) - a) * Λ ^ m ≤ c * w (η g)

/-- The automorphism `h` moves the coefficients of the arc `φ` by at most `c`: every coefficient
`φ_m(g)` has `|h(φ_m(g)) - φ_m(g)| Λ^m ≤ c |η(g)|`. -/
def ArcCoeffsMovedLe (η : K →ₐ[k] P) (φ : K →ₐ[k] PowerSeries P) (Λ : ℝ≥0) (h : P ≃ₐ[k] P)
    (c : ℝ≥0) : Prop :=
  ∀ g m, w (h (coeff m (φ g)) - coeff m (φ g)) * Λ ^ m ≤ c * w (η g)

end Arcs

section Settings

variable (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]

/-- The existence of restricted series lifts. Let `(P, w)` be a spherically complete valued field
of characteristic `p`, `P₀ ⊆ K'` subfields with `P₀` perfect and onto all values, `K'` and `N`
closed, `u` an orthonormal `p`-basis of `K'`, `A ⊆ N` a subring with an affinoid presentation
over `K'`, and `D` a lift of an action of the additive group on the reduction of `A`. Then there
is a restricted series lift `φ : A → P[[X]]` of `D` with coefficients in `N`. -/
def ExistsRestrictedSeriesLift : Prop :=
  ∀ (P : Type u) [Field P] [CharP P p] (w : Valuation P ℝ≥0), IsSphericallyComplete w →
    ∀ (P₀ K' N : Subfield P) (A : Subring P) (r : ℕ) (a : Fin r → P) (j : ℕ) (u : Fin j → K')
      (D : ℕ → A → A), IsPerfectFullValueGroup w p P₀ → P₀ ≤ K' →
      IsValuedClosed w (K' : Set P) → IsValuedClosed w (N : Set P) → A ≤ N.toSubring →
      IsOrthonormalPBasis p (w.comap K'.subtype) u → IsAffinoidPresentation w K' A a →
      IsLiftOfGaAction w K' A D → ∃ φ : A →+* PowerSeries P, IsRestrictedSeriesLift w K' N A D φ

variable {K : Type u} [Field K] [Algebra k K] (v : Valuation K ℝ≥0)

/-- A valued curve setting of `(K, v)` over `k`.

* Fields. `(P, w)` is a large valued field of characteristic `p` with an isometric
  `k`-embedding `η : K → P`. `P₀ ⊆ K'` are subfields of `P`, with `P₀` perfect, onto all values
  and containing `k`. `K'` is closed with an orthonormal `p`-basis `u`. `N` is closed, small
  (`Singularity.Hull.IsSmallSet`), has Gauss points, and every isometric embedding over `k` of a
  subfield of `N` into `P` extends to an isometric automorphism of `P`. If `η(h)` is near the
  `p^e`-th power of an element of `N`, it is as near the `p^e`-th power of an element of `η(K)`.
* Curve. `A ⊆ N` is a subring containing `η(K)` with an affinoid presentation over `K'`, and `D`
  lifts an action of the additive group on the reduction of `A`. Some power `η(g)^(p^e)` of
  every `g ≠ 0` is approximated by an element of `K'` to within less than `|η(g)|^(p^e)`.
* Scale. `λ ∈ P₀` is nonzero; the arc of a lift is rescaled by `λ⁻¹`.

The action of isometries on points of the curve is not a field: the clause
`Singularity.Arc.CurveSetting.HasLiftedAct` is a sufficient condition for the bound on the arc of
a lift that the pre-arc uses (`Singularity.Arc.CurveSetting.LiftArcMovedLe`). -/
structure CurveSetting where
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
  /-- The field of constants of the curve. -/
  K' : Subfield P
  /-- The closed small field holding the coefficients. -/
  N : Subfield P
  /-- The ring of the curve. -/
  A : Subring P
  scal : IsPerfectFullValueGroup w p P₀
  algebraMap_mem : ∀ c : k, algebraMap k P c ∈ P₀
  P₀_le : P₀ ≤ K'
  A_le : A ≤ N.toSubring
  mem_A : ∀ g, η g ∈ A
  isValuedClosed_N : IsValuedClosed w (N : Set P)
  isValuedClosed_K' : IsValuedClosed w (K' : Set P)
  approx : ∀ (h : K) (e : ℕ) (Z : P), Z ∈ N → ∀ s : ℝ≥0, w (η h - Z ^ p ^ e) < s →
    ∃ a : K, w (η (h - a ^ p ^ e)) < s
  /-- The length of the orthonormal `p`-basis of `K'`. -/
  j : ℕ
  /-- The orthonormal `p`-basis of `K'`. -/
  u : Fin j → K'
  isOrthonormalPBasis_u : IsOrthonormalPBasis p (w.comap K'.subtype) u
  hasGaussPoints : HasGaussPoints (k := k) w (N : Set P)
  isSmallSet : IsSmallSet w (N : Set P)
  extend : ∀ (M : Subfield P) (x : M →+* P), M ≤ N → (∀ c : k, algebraMap k P c ∈ M) →
    (∀ g, w (x g) = w g) → (∀ (c : k) (h : algebraMap k P c ∈ M), x ⟨_, h⟩ = algebraMap k P c) →
    ∃ g : P ≃ₐ[k] P, (∀ z, w (g z) = w z) ∧ ∀ z : M, g z = x z
  /-- The number of generators of the curve. -/
  r : ℕ
  /-- The generators of the curve. -/
  gen : Fin r → P
  aff : IsAffinoidPresentation w K' A gen
  const : ∀ g : K, g ≠ 0 → ∃ e : ℕ, ∃ c ∈ K', w (η g ^ p ^ e - c) < w (η g) ^ p ^ e
  /-- The lift of the action of the additive group. -/
  D : ℕ → A → A
  ga : IsLiftOfGaAction w K' A D
  /-- The scale of the action. -/
  lam : P
  lam_mem : lam ∈ P₀
  lam_ne : lam ≠ 0

attribute [instance] CurveSetting.instField CurveSetting.instAlgebra CurveSetting.instCharP

namespace CurveSetting

/-- The action of isometries on points of the curve, the former action clause of a curve
setting, kept as a sufficient condition for `Singularity.Arc.CurveSetting.LiftArcMovedLe`
(`Singularity.Arc.CurveSetting.liftArcMovedLe_of_hasLiftedAct`). For every isometry `h` of `P`
fixing `η(K)` and every point `x` of the curve bounded and close to the inclusion at which `D` has
the value `t`, `|t| ≤ 1`, there is another such point `x'` at which `D` has the value
`h(λ t) / λ` and which agrees with `h ∘ x` on `η(K)` up to a uniform factor `c < 1`:
`|x'(η(g)) - h(x(η(g)))| ≤ c |η(g)|`. -/
def HasLiftedAct (S : CurveSetting k p v) : Prop :=
  ∀ h : S.P ≃ₐ[k] S.P, IsIsometryFixing S.w (Set.range S.η) h → ∀ t : S.P, S.w t ≤ 1 →
    ∀ x : S.A →+* S.P, IsBoundedCloseToInclusion S.w S.K' S.A x → HasResidueFlowAt S.w S.D t x →
      ∃ x' : S.A →+* S.P, IsBoundedCloseToInclusion S.w S.K' S.A x' ∧
        (∃ c : ℝ≥0, c < 1 ∧ ∀ g,
          S.w (x' ⟨S.η g, S.mem_A g⟩ - h (x ⟨S.η g, S.mem_A g⟩)) ≤ c * S.w (S.η g)) ∧
          HasResidueFlowAt S.w S.D (h (S.lam * t) / S.lam) x'

end CurveSetting

/-- A pre-arc with large residue field for `(K, v)` over `k`.

* `(P, w)` is a large valued field of characteristic `p` with an isometric `k`-embedding
  `η : K → P`, and `φ : K → P[[X]]` is a convergent arc of radius `Λ` over `η`, non-null, with
  the group law at a generic pair.
* `F` and `N` are fields with `η(K) ⊆ F ⊆ N` and `F^(p^a) ⊆ η(K)`, and an element `α` with
  `α^(p^e) ∈ F` within `r` of `η(K) ⊔ N^(p^a)` is within `r` of `η(K)`. The tensor norm
  condition implies this (`Singularity.Arc.exists_mem_sub_lt_of_hasTensorNorm`).
* The coefficients of `φ` lie near `η(K) ⊔ N^(p^a)`, and `F` together with the coefficients of
  `φ` form a set smaller than the residue field.
* Every isometry of `P` fixing `F` moves the coefficients of `φ` by a factor `c < 1`. -/
structure PreArc where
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
  /-- The arc. -/
  φ : K →ₐ[k] PowerSeries P
  /-- The radius of the arc. -/
  Λ : ℝ≥0
  isConvergentArc : IsConvergentArc w η φ Λ
  isNonNullArc : IsNonNullArc w η φ Λ
  hasGroupLaw : HasGroupLawAtGenericPair w η φ Λ
  /-- The field fixed by the isometries. -/
  F : IntermediateField k P
  /-- The field of coefficients. -/
  N : Subfield P
  /-- The Frobenius exponent. -/
  a : ℕ
  fieldRange_le : η.fieldRange ≤ F
  le_N : F.toSubfield ≤ N
  frobenius_le : iterateFrobeniusImage p a F.toSubfield ≤ η.fieldRange.toSubfield
  approx : ∀ (α y : P) (e : ℕ) (r : ℝ≥0), α ^ p ^ e ∈ F →
    y ∈ η.fieldRange.toSubfield ⊔ iterateFrobeniusImage p a N → w (α - y) < r →
    ∃ x ∈ η.fieldRange.toSubfield, w (α - x) < r
  coeffsNear : ArcCoeffsNear w η φ Λ
    ((η.fieldRange.toSubfield ⊔ iterateFrobeniusImage p a N : Subfield P) : Set P)
  isSmallSet : IsSmallSet w ((F : Set P) ∪ Set.range fun x : K × ℕ => coeff x.2 (φ x.1))
  movedLe : ∀ h : P ≃ₐ[k] P, IsIsometryFixing w (F : Set P) h →
    ∃ c : ℝ≥0, c < 1 ∧ ArcCoeffsMovedLe w η φ Λ h c

attribute [instance] PreArc.instField PreArc.instAlgebra PreArc.instCharP

/-- `(K, v)` has a pre-arc with large residue field over `k`. -/
def PreArcWithLargeResidueField : Prop :=
  Nonempty (PreArc k p v)

end Settings

namespace CurveSetting

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [Algebra k K]
  {v : Valuation K ℝ≥0} (S : CurveSetting k p v)

/-- A curve setting has a restricted series lift, given the existence of restricted series
lifts. -/
theorem exists_lift (hL : ExistsRestrictedSeriesLift.{u} p) :
    ∃ φ₀ : S.A →+* PowerSeries S.P, IsRestrictedSeriesLift S.w S.K' S.N S.A S.D φ₀ :=
  hL S.P S.w S.isLarge.isSphericallyComplete S.P₀ S.K' S.N S.A S.r S.gen S.j S.u S.D S.scal
    S.P₀_le S.isValuedClosed_K' S.isValuedClosed_N S.A_le S.isOrthonormalPBasis_u S.aff S.ga

/-- The field `K'` lies in the ring of the curve. -/
theorem mem_A_of_mem_K' {x : S.P} (hx : x ∈ S.K') : x ∈ S.A :=
  S.aff.2.2.1 hx

/-- The field `P₀` lies in the ring of the curve. -/
theorem mem_A_of_mem_P₀ {x : S.P} (hx : x ∈ S.P₀) : x ∈ S.A :=
  S.mem_A_of_mem_K' (S.P₀_le hx)

/-- Every element of `P₀` has a `p^e`-th root in `P₀`. -/
theorem exists_pow_pow_eq {x : S.P} (hx : x ∈ S.P₀) (e : ℕ) :
    ∃ y ∈ S.P₀, y ^ p ^ e = x := by
  induction e with
  | zero => exact ⟨x, hx, by simp⟩
  | succ e ih =>
    obtain ⟨y, hy, rfl⟩ := ih
    obtain ⟨z, hz, rfl⟩ := S.scal.1 y hy
    exact ⟨z, hz, by rw [pow_succ', pow_mul]⟩

variable {S}

/-- A restricted series lift is constant on `P₀`. -/
theorem lift_eq_C {φ₀ : S.A →+* PowerSeries S.P}
    (hφ₀ : IsRestrictedSeriesLift S.w S.K' S.N S.A S.D φ₀) {x : S.P} (hx : x ∈ S.P₀) :
    φ₀ ⟨x, S.mem_A_of_mem_P₀ hx⟩ = C x := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  rw [eq_C_of_forall_exists_pow p hp (φ₀ ⟨x, S.mem_A_of_mem_P₀ hx⟩) fun e => ?_,
    ← coeff_zero_eq_constantCoeff_apply, (hφ₀.1 _).2]
  obtain ⟨y, hy, hyx⟩ := S.exists_pow_pow_eq hx e
  refine ⟨φ₀ ⟨y, S.mem_A_of_mem_P₀ hy⟩, ?_⟩
  rw [← map_pow]
  congr 1
  exact Subtype.ext hyx.symm

/-- The rescaling of a constant series is the constant series. -/
theorem rescale_C {R : Type*} [CommRing R] (a c : R) : rescale a (C c) = C c := by
  ext n
  rw [coeff_rescale, coeff_C]
  split_ifs with hn
  · rw [hn, pow_zero, one_mul]
  · rw [mul_zero]

variable (S) in
/-- The arc of a restricted series lift `φ₀`: `g ↦ φ₀(η(g))(X / λ)`. -/
def arc {φ₀ : S.A →+* PowerSeries S.P} (hφ₀ : IsRestrictedSeriesLift S.w S.K' S.N S.A S.D φ₀) :
    K →ₐ[k] PowerSeries S.P where
  toRingHom := (rescale S.lam⁻¹).comp (φ₀.comp (S.η.toRingHom.codRestrict S.A S.mem_A))
  commutes' c := by
    have h : S.η.toRingHom.codRestrict S.A S.mem_A (algebraMap k K c) =
        ⟨algebraMap k S.P c, S.mem_A_of_mem_P₀ (S.algebraMap_mem c)⟩ :=
      Subtype.ext (S.η.commutes c)
    change rescale S.lam⁻¹ (φ₀ (S.η.toRingHom.codRestrict S.A S.mem_A (algebraMap k K c))) = _
    rw [h, lift_eq_C hφ₀ (S.algebraMap_mem c), rescale_C, PowerSeries.algebraMap_apply]

variable {φ₀ : S.A →+* PowerSeries S.P} (hφ₀ : IsRestrictedSeriesLift S.w S.K' S.N S.A S.D φ₀)

/-- The coefficients of the arc of a lift: `φ_m(g) = λ^(-m) φ₀(η(g))_m`. -/
theorem coeff_arc (g : K) (m : ℕ) :
    coeff m (S.arc hφ₀ g) = S.lam⁻¹ ^ m * coeff m (φ₀ ⟨S.η g, S.mem_A g⟩) :=
  coeff_rescale _ _ _

/-- The scaled coefficients of the arc of a lift are the coefficients of the lift:
`|φ_m(g)| |λ|^m = |φ₀(η(g))_m|`. -/
theorem valuation_coeff_arc_mul (g : K) (m : ℕ) :
    S.w (coeff m (S.arc hφ₀ g)) * S.w S.lam ^ m = S.w (coeff m (φ₀ ⟨S.η g, S.mem_A g⟩)) := by
  have hl : S.w S.lam ≠ 0 := (Valuation.ne_zero_iff _).2 S.lam_ne
  rw [coeff_arc, map_mul, map_pow, map_inv₀, mul_right_comm, ← mul_pow, inv_mul_cancel₀ hl,
    one_pow, one_mul]

include hφ₀ in
/-- The higher coefficients of a lift at `η(g)`, `g ≠ 0`, are smaller than `|η(g)|`. -/
theorem valuation_coeff_lift_lt {g : K} (hg : g ≠ 0) {m : ℕ} (hm : 0 < m) :
    S.w (coeff m (φ₀ ⟨S.η g, S.mem_A g⟩)) < S.w (S.η g) := by
  obtain ⟨e, c, hc, hlt⟩ := S.const g hg
  obtain ⟨c₀, hc₀, hK'⟩ := hφ₀.2.2
  set y : S.A := ⟨S.η g, S.mem_A g⟩
  set cA : S.A := ⟨c, S.mem_A_of_mem_K' hc⟩
  have hp : 0 < p ^ e := pow_pos (Fact.out : p.Prime).pos e
  have hpos : 0 < S.w (S.η g) := by
    rw [pos_iff_ne_zero, Valuation.ne_zero_iff]
    exact (map_ne_zero S.η).2 hg
  have hwc : S.w c = S.w (S.η g) ^ p ^ e := by
    rw [← map_pow]
    refine S.w.map_eq_of_sub_lt ?_
    rwa [Valuation.map_sub_swap, map_pow]
  have hsplit : φ₀ y ^ p ^ e = φ₀ cA + φ₀ (y ^ p ^ e - cA) := by
    rw [← map_pow, ← map_add, add_sub_cancel]
  have hm' : 0 < p ^ e * m := Nat.mul_pos hp hm
  have h1 : S.w (coeff (p ^ e * m) (φ₀ cA)) < S.w (S.η g) ^ p ^ e := by
    refine (hK' cA hc _ hm').trans_lt ?_
    rw [show S.w (cA : S.P) = S.w c from rfl, hwc]
    exact mul_lt_of_lt_one_left (pow_pos hpos _) hc₀
  have h2 : S.w (coeff (p ^ e * m) (φ₀ (y ^ p ^ e - cA))) < S.w (S.η g) ^ p ^ e := by
    refine ((hφ₀.1 _).1.1 _).2.trans_lt ?_
    simpa [y, cA] using hlt
  have h3 : S.w (coeff m (φ₀ y)) ^ p ^ e < S.w (S.η g) ^ p ^ e := by
    rw [← map_pow, ← coeff_pow_char_pow_mul p, hsplit, map_add]
    exact (S.w.map_add _ _).trans_lt (max_lt h1 h2)
  exact lt_of_pow_lt_pow_left₀ _ (by positivity) h3

/-- The arc of a restricted series lift is convergent of radius `|λ|`. -/
theorem isConvergentArc_arc : IsConvergentArc S.w S.η (S.arc hφ₀) (S.w S.lam) where
  pos := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 S.lam_ne)
  const g := by rw [coeff_arc, pow_zero, one_mul, (hφ₀.1 _).2]
  conv g := by
    simp_rw [valuation_coeff_arc_mul hφ₀]
    exact (hφ₀.1 _).1.2
  lt g hg m hm := by
    rw [valuation_coeff_arc_mul hφ₀]
    exact valuation_coeff_lift_lt hφ₀ hg hm

/-- The coefficients of the arc of a lift lie in `N`. -/
theorem coeff_arc_mem (g : K) (m : ℕ) : coeff m (S.arc hφ₀ g) ∈ S.N := by
  rw [coeff_arc]
  refine S.N.mul_mem (S.N.pow_mem (S.N.inv_mem (S.A_le (S.mem_A_of_mem_P₀ S.lam_mem))) _) ?_
  exact ((hφ₀.1 _).1.1 m).1

/-- The field `η(K)` lies in `N`. -/
theorem fieldRange_le_N : S.η.fieldRange.toSubfield ≤ S.N := by
  rintro _ ⟨g, rfl⟩
  exact S.A_le (S.mem_A g)

/-- The coefficients of the arc of a lift lie near `η(K) ⊔ N`, indeed in it. -/
theorem arcCoeffsNear_arc : ArcCoeffsNear S.w S.η (S.arc hφ₀) (S.w S.lam)
    ((S.η.fieldRange.toSubfield ⊔ iterateFrobeniusImage p 0 S.N : Subfield S.P) : Set S.P) := by
  refine ⟨0, one_pos, fun g m _ => ⟨coeff m (S.arc hφ₀ g), ?_, by simp⟩⟩
  rw [iterateFrobeniusImage_zero]
  exact (le_sup_right : S.N ≤ _) (coeff_arc_mem hφ₀ g m)

/-- The field `η(K)` and the coefficients of the arc of a lift form a set smaller than the
residue field. -/
theorem isSmallSet_arc : IsSmallSet S.w
    ((S.η.fieldRange : Set S.P) ∪ Set.range fun x : K × ℕ => coeff x.2 (S.arc hφ₀ x.1)) := by
  have hsub : (S.η.fieldRange : Set S.P) ∪ Set.range (fun x : K × ℕ => coeff x.2 (S.arc hφ₀ x.1))
      ⊆ S.N := by
    rintro _ (hx | ⟨x, rfl⟩)
    · exact fieldRange_le_N hx
    · exact coeff_arc_mem hφ₀ x.1 x.2
  exact ⟨(mk_le_mk_of_subset hsub).trans_lt S.isSmallSet.1, S.isSmallSet.2⟩

/-- The approximation clause of the pre-arc of a curve setting, with `F = η(K)` and `a = 0`. -/
theorem exists_fieldRange_sub_lt {α y : S.P} {e : ℕ} {r : ℝ≥0}
    (hα : α ^ p ^ e ∈ S.η.fieldRange)
    (hy : y ∈ S.η.fieldRange.toSubfield ⊔ iterateFrobeniusImage p 0 S.N) (hr : S.w (α - y) < r) :
    ∃ x ∈ S.η.fieldRange.toSubfield, S.w (α - x) < r := by
  obtain ⟨h, hh⟩ := AlgHom.mem_fieldRange.1 hα
  rw [iterateFrobeniusImage_zero, sup_eq_right.2 fieldRange_le_N] at hy
  have hq : p ^ e ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  obtain ⟨a, ha⟩ := S.approx h e y hy (r ^ p ^ e) (by
    rw [hh, ← sub_pow_char_pow, map_pow]
    exact pow_lt_pow_left₀ hr zero_le hq)
  refine ⟨S.η a, ⟨a, rfl⟩, lt_of_pow_lt_pow_left₀ (p ^ e) zero_le ?_⟩
  rwa [← map_pow, sub_pow_char_pow, ← hh, ← map_pow, ← map_sub]

/-- The arc of a restricted series lift is a pre-arc with large residue field, with `F = η(K)`
and `a = 0`, once it is non-null, has the group law at a generic pair, and every isometry of `P`
fixing `η(K)` moves its coefficients by a factor less than `1`. -/
theorem preArcWithLargeResidueField_of_arc (hnn : IsNonNullArc S.w S.η (S.arc hφ₀) (S.w S.lam))
    (hgl : HasGroupLawAtGenericPair S.w S.η (S.arc hφ₀) (S.w S.lam))
    (hmv : ∀ h : S.P ≃ₐ[k] S.P, IsIsometryFixing S.w (S.η.fieldRange : Set S.P) h →
      ∃ c : ℝ≥0, c < 1 ∧ ArcCoeffsMovedLe S.w S.η (S.arc hφ₀) (S.w S.lam) h c) :
    PreArcWithLargeResidueField k p v :=
  ⟨{ P := S.P
     w := S.w
     isLarge := S.isLarge
     η := S.η
     iso := S.iso
     φ := S.arc hφ₀
     Λ := S.w S.lam
     isConvergentArc := isConvergentArc_arc hφ₀
     isNonNullArc := hnn
     hasGroupLaw := hgl
     F := S.η.fieldRange
     N := S.N
     a := 0
     fieldRange_le := le_rfl
     le_N := fieldRange_le_N
     frobenius_le := by rw [iterateFrobeniusImage_zero]
     approx _ _ _ _ := exists_fieldRange_sub_lt
     coeffsNear := arcCoeffsNear_arc hφ₀
     isSmallSet := isSmallSet_arc hφ₀
     movedLe := hmv }⟩

end CurveSetting

end Arc

end Singularity
