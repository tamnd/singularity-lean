/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.MvPolynomial.MonomialOrder
import Mathlib.RingTheory.MvPolynomial.Tower
import Singularity.Flows.Proof.Frame.Triangular

/-!
# Wound transporters: the interfaces

This file is part of item F32 of the plan for the proof of Statement F (issue #1434). It states the bound on wound transporters and the inputs of its proof, and proves the bound from the inputs.

Let `κ` be a field of characteristic `p` with a finite `p`-basis `u`, and let `J` be a wound set of polynomials of bounded total degree over `κ` (item F27). Let `E` be a field with a rank one valuation `v` in which every value is the value of an element with all `p`-power roots, and let `φ₁ φ₂ : κ → E` be ring maps of absolute value `1` on nonzero elements such that `φ₁ ∘ u`, extended by some `b`, is an orthonormal `p`-basis of `E`. The bound (`Singularity.Wound.UnitriangularNormLeOneOfWound`) says that every lower unitriangular matrix `τ` over `E` whose linear substitution carries the span of `φ₁ J` onto the span of `φ₂ J` has entries of absolute value at most `1`.

The proof is an induction on the length of a unipotent tower containing `τ`.

* A unipotent tower of length `n` (`Singularity.Wound.UnipotentTower κ m n`) is a lower unitriangular matrix `S` of polynomials in `n` coordinates, with polynomials `ξ` in the matrix entries that read the coordinates back. Its points over a `κ`-algebra are closed under products and inverses, and in a product of two points whose first `i` coordinates vanish, the first `i` coordinates vanish and coordinate `i` is the sum.
* Woundness of `J` gives a character `c` of the tower, a polynomial in the entries that is additive on points, which vanishes on the stabilizer of the span of `J` and is integral at points carrying the span of `J` to a space with an integral monic triangular basis (`Singularity.Wound.CharacterVanishingOnStabilizer`).
* After a change of the tower, `c` is an additive polynomial `∑ l, ∑ i ≤ d l, α l i * y l ^ p ^ i` in the first `r > 0` coordinates `y`, whose principal part `∑ l, α l (d l) * y l ^ p ^ d l` is anisotropic over `κ` (`Singularity.Wound.CharacterSplitting`).
* Since `u` is a `p`-basis whose image stays orthonormal, the principal part keeps the size of `y` (`Singularity.Wound.AnisotropicNormPreserving`), so an integral value of `c` forces integral `y`.
* Dividing `τ` by the integral point with coordinates `(y, 0)` gives a point of a tower of smaller length, and the induction applies.

The inputs are stated here as propositions, so that their proofs can proceed in parallel: `Singularity.Wound.TowersAndMonicBases` (the full unitriangular tower, the subtower where the first coordinates vanish, and integral monic triangular bases), `Singularity.Wound.CharacterVanishingOnStabilizer`, `Singularity.Wound.CharacterSplitting` (with the three statements on additive polynomials it rests on: `Singularity.Wound.AnisotropicKernelConstant`, `Singularity.Wound.AdditiveNormalForm` and `Singularity.Wound.CocycleIsCoboundary`) and `Singularity.Wound.AnisotropicNormPreserving`.

## Main definitions

* `Singularity.Wound.UnipotentTower κ m n`, its points `UnipotentTower.points` and its characters `UnipotentTower.IsCharacter`.
* `Singularity.Wound.additivePolyEval p d α y` and `Singularity.Wound.IsAnisotropic p d α`.
* `Singularity.Wound.HasMonicTriangularBasisOver mo O V`: the space `V` has a basis of monic polynomials with coefficients in `O` and pairwise distinct leading monomials.
* `Singularity.Wound.UnitriangularNormLeOneOfWound p`: the bound on wound transporters.

## Main results

* `Singularity.Wound.valuation_le_one_of_additivePolyEval`: an additive polynomial with integral coefficients whose principal part keeps the size of its arguments takes integral values only at integral arguments.
* `Singularity.Wound.unitriangularNormLeOneOfWound_of_inputs`: the bound on wound transporters follows from the inputs.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPolynomial NNReal

universe u

namespace Singularity

namespace Wound

section Tower

variable {m : ℕ}

/-- The entries of a square matrix, as a function on pairs of indices. -/
def entries {R : Type*} (g : Matrix (Fin m) (Fin m) R) : Fin m × Fin m → R := fun z => g z.1 z.2

/-- **Unipotent towers.** A unipotent tower of length `n` in the lower unitriangular `m × m`
matrices over `κ`: a lower unitriangular matrix `S` of polynomials in `n` coordinates, and
polynomials `ξ` in the matrix entries reading the coordinates back. Over every `κ`-algebra the
points `S x` are closed under products and inverses. In a product of two points whose first `i`
coordinates vanish, the first `i` coordinates vanish and coordinate `i` is the sum. -/
structure UnipotentTower (κ : Type u) [Field κ] (m n : ℕ) where
  /-- The generic point of the tower. -/
  S : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) κ)
  /-- The coordinates, as polynomials in the matrix entries. -/
  ξ : Fin n → MvPolynomial (Fin m × Fin m) κ
  isLowerUnitriangular : IsLowerUnitriangular S
  map_zero : S.map (aeval (0 : Fin n → κ)) = 1
  aeval_ξ : ∀ i, aeval (entries S) (ξ i) = X i
  mul : ∀ (R : Type u) [CommRing R] [Algebra κ R] (x y : Fin n → R), ∃ z : Fin n → R,
    S.map (aeval x) * S.map (aeval y) = S.map (aeval z) ∧
      ∀ i, (∀ l < i, x l = 0 ∧ y l = 0) → (∀ l < i, z l = 0) ∧ z i = x i + y i
  inv : ∀ (R : Type u) [CommRing R] [Algebra κ R] (x : Fin n → R), ∃ y : Fin n → R,
    S.map (aeval x) * S.map (aeval y) = 1 ∧ ∀ i, (∀ l < i, x l = 0) → ∀ l < i, y l = 0

namespace UnipotentTower

variable {κ : Type u} [Field κ] {n : ℕ}

/-- The points of a tower over a `κ`-algebra `R`: the matrices `S x` for `x : Fin n → R`. -/
def points (T : UnipotentTower κ m n) (R : Type u) [CommRing R] [Algebra κ R] :
    Set (Matrix (Fin m) (Fin m) R) :=
  Set.range fun x : Fin n → R => T.S.map (aeval x)

/-- A character of a tower: a polynomial in the matrix entries that is additive on the points of
the tower over every `κ`-algebra. -/
def IsCharacter (T : UnipotentTower κ m n) (c : MvPolynomial (Fin m × Fin m) κ) : Prop :=
  ∀ (R : Type u) [CommRing R] [Algebra κ R], ∀ g ∈ T.points R, ∀ h ∈ T.points R,
    aeval (entries (g * h)) c = aeval (entries g) c + aeval (entries h) c

variable {T : UnipotentTower κ m n} {R : Type u} [CommRing R] [Algebra κ R]

theorem isLowerUnitriangular_of_mem_points {g : Matrix (Fin m) (Fin m) R}
    (hg : g ∈ T.points R) : IsLowerUnitriangular g := by
  obtain ⟨x, rfl⟩ := hg
  exact T.isLowerUnitriangular.map (aeval x).toRingHom

theorem mul_mem_points {g h : Matrix (Fin m) (Fin m) R} (hg : g ∈ T.points R)
    (hh : h ∈ T.points R) : g * h ∈ T.points R := by
  obtain ⟨x, rfl⟩ := hg
  obtain ⟨y, rfl⟩ := hh
  obtain ⟨z, hz, -⟩ := T.mul R x y
  exact ⟨z, hz.symm⟩

/-- The coordinates of a point are read back by `ξ`. -/
theorem aeval_entries_ξ (x : Fin n → R) (i : Fin n) :
    aeval (entries (T.S.map (aeval x))) (T.ξ i) = x i := by
  have h := congrArg (aeval x) (T.aeval_ξ i)
  rw [aeval_X, comp_aeval_apply] at h
  exact h

/-- A character vanishes at the identity. -/
theorem IsCharacter.aeval_one {c : MvPolynomial (Fin m × Fin m) κ} (hc : T.IsCharacter c)
    {g h : Matrix (Fin m) (Fin m) R} (hg : g ∈ T.points R) (hh : h ∈ T.points R)
    (hgh : g * h = 1) : aeval (entries (1 : Matrix (Fin m) (Fin m) R)) c = 0 := by
  have h1 : (1 : Matrix (Fin m) (Fin m) R) ∈ T.points R := hgh ▸ mul_mem_points hg hh
  have := hc R 1 h1 1 h1
  rw [mul_one] at this
  exact left_eq_add.mp this

end UnipotentTower

end Tower

section Additive

variable (p : ℕ)

/-- The additive polynomial `∑ l, ∑ i ≤ d l, α l i * y l ^ p ^ i` evaluated at `y`. -/
noncomputable def additivePolyEval {κ R : Type*} [Field κ] [CommRing R] [Algebra κ R] {r : ℕ}
    (d : Fin r → ℕ) (α : Fin r → ℕ → κ) (y : Fin r → R) : R :=
  ∑ l, ∑ i ∈ Finset.range (d l + 1), algebraMap κ R (α l i) * y l ^ p ^ i

/-- The principal part `∑ l, α l (d l) * y l ^ p ^ d l` of an additive polynomial is anisotropic
over `κ`: it vanishes only at `y = 0`. -/
def IsAnisotropic {κ : Type*} [Field κ] {r : ℕ} (d : Fin r → ℕ) (α : Fin r → ℕ → κ) : Prop :=
  ∀ y : Fin r → κ, ∑ l, α l (d l) * y l ^ p ^ d l = 0 → y = 0

/-- **Anisotropic kernels are constant.** Polynomials without constant term at which an additive
polynomial with anisotropic principal part vanishes are zero. -/
def AnisotropicKernelConstant [Fact p.Prime] : Prop :=
  ∀ (κ : Type u) [Field κ] [CharP κ p] (r : ℕ) (d : Fin r → ℕ) (α : Fin r → ℕ → κ),
    IsAnisotropic p d α → ∀ (σ : Type) (f : Fin r → MvPolynomial σ κ),
      additivePolyEval p d α f = 0 → (∀ l, constantCoeff (f l) = 0) → f = 0

/-- **Normal form of additive polynomials.** A nonzero additive polynomial in `s` variables is,
after an invertible additive polynomial change of the variables, an additive polynomial with
anisotropic principal part in the first `r > 0` new variables. -/
def AdditiveNormalForm [Fact p.Prime] : Prop :=
  ∀ (κ : Type u) [Field κ] [CharP κ p] (s : ℕ) (d : Fin s → ℕ) (α : Fin s → ℕ → κ),
    (∃ l, ∃ i ≤ d l, α l i ≠ 0) →
    ∃ (r e : ℕ) (ψ : Fin (r + e) → MvPolynomial (Fin s) κ)
      (ψ' : Fin s → MvPolynomial (Fin (r + e)) κ) (d' : Fin r → ℕ) (α' : Fin r → ℕ → κ),
      0 < r ∧ r + e = s ∧ IsAnisotropic p d' α' ∧ (∀ i, aeval ψ' (ψ i) = X i) ∧
      (∀ i, aeval ψ (ψ' i) = X i) ∧
      ∀ (R : Type u) [CommRing R] [Algebra κ R] (y z : Fin s → R),
        (∀ i, aeval (y + z) (ψ i) = aeval y (ψ i) + aeval z (ψ i)) ∧
          additivePolyEval p d α y =
            additivePolyEval p d' α' fun l => aeval y (ψ (Fin.castAdd e l))

/-- **Cocycles are coboundaries for anisotropic forms.** If an additive polynomial with
anisotropic principal part, applied to polynomials `f` in two variables without constant term,
is the coboundary `γ (X 0 + X 1) - γ (X 0) - γ (X 1)` of a polynomial `γ`, then each `f l` is the
coboundary of a polynomial without constant term. -/
def CocycleIsCoboundary [Fact p.Prime] : Prop :=
  ∀ (κ : Type u) [Field κ] [CharP κ p] (r : ℕ) (d : Fin r → ℕ) (α : Fin r → ℕ → κ),
    IsAnisotropic p d α → ∀ (f : Fin r → MvPolynomial (Fin 2) κ) (γ : Polynomial κ),
      additivePolyEval p d α f = Polynomial.aeval (X 0 + X 1 : MvPolynomial (Fin 2) κ) γ -
        Polynomial.aeval (X 0) γ - Polynomial.aeval (X 1) γ →
      (∀ l, constantCoeff (f l) = 0) →
      ∃ e : Fin r → Polynomial κ, (∀ l, (e l).coeff 0 = 0) ∧ ∀ l,
        f l = Polynomial.aeval (X 0 + X 1 : MvPolynomial (Fin 2) κ) (e l) -
          Polynomial.aeval (X 0) (e l) - Polynomial.aeval (X 1) (e l)

variable {m n : ℕ}

/-- A splitting of the character `c` of the tower `T`: a tower `T'` with the same points, whose
first `r > 0` coordinates are characters of `T`, such that `c` is an additive polynomial with
anisotropic principal part in these coordinates. -/
def IsCharacterSplitting {κ : Type u} [Field κ] (T : UnipotentTower κ m n)
    (c : MvPolynomial (Fin m × Fin m) κ) : Prop :=
  ∃ (r e : ℕ) (T' : UnipotentTower κ m (r + e)) (d : Fin r → ℕ) (α : Fin r → ℕ → κ),
    0 < r ∧ r + e = n ∧ IsAnisotropic p d α ∧ (∀ l, T.IsCharacter (T'.ξ (Fin.castAdd e l))) ∧
    ∀ (R : Type u) [CommRing R] [Algebra κ R], T'.points R = T.points R ∧
      ∀ g ∈ T.points R, aeval (entries g) c =
        additivePolyEval p d α fun l => aeval (entries g) (T'.ξ (Fin.castAdd e l))

/-- **Character splitting.** Every character of a tower that is not identically zero splits. -/
def CharacterSplitting [Fact p.Prime] : Prop :=
  ∀ (κ : Type u) [Field κ] [CharP κ p] (m n : ℕ) (T : UnipotentTower κ m n)
    (c : MvPolynomial (Fin m × Fin m) κ),
    T.IsCharacter c → aeval (entries T.S) c ≠ 0 → IsCharacterSplitting p T c

/-- **Anisotropic principal parts keep the size.** If `u` is a `p`-basis of `κ` whose image under
`φ` extends to an orthonormal `p`-basis of `E`, then the value of an anisotropic principal part
at `y` is at least `v (y l) ^ p ^ d l` for every `l`. -/
def AnisotropicNormPreserving [Fact p.Prime] : Prop :=
  ∀ (κ : Type u) [Field κ] [CharP κ p] (j r : ℕ) (u : Fin j → κ) (d : Fin r → ℕ)
    (α : Fin r → ℕ → κ), IsAbsolutePBasis p u → IsAnisotropic p d α →
    ∀ (E : Type u) [Field E] [CharP E p] (v : Valuation E ℝ≥0) (φ : κ →+* E) (e : ℕ)
      (b : Fin e → E), (∀ x, x ≠ 0 → v (φ x) = 1) →
      IsOrthonormalPBasis p v (Sum.elim (fun s => φ (u s)) b) →
      ∀ (y : Fin r → E) (l : Fin r), v (y l) ^ p ^ d l ≤ v (∑ l, φ (α l (d l)) * y l ^ p ^ d l)

end Additive

section Bases

variable {m : ℕ}

/-- A monomial order on `m` variables in which `X l < X a` for `l < a`. -/
def IsIncreasingOnVariables (mo : MonomialOrder.{0, 0} (Fin m)) : Prop :=
  ∀ l a : Fin m, l < a → mo.toSyn (Finsupp.single l 1) < mo.toSyn (Finsupp.single a 1)

/-- The space `V` has a basis of monic polynomials with coefficients in `O` whose leading
monomials are pairwise distinct. -/
def HasMonicTriangularBasisOver (mo : MonomialOrder.{0, 0} (Fin m)) {R : Type*} [Field R]
    (O : Subring R) (V : Submodule R (MvPolynomial (Fin m) R)) : Prop :=
  ∃ (r : ℕ) (G : Fin r → MvPolynomial (Fin m) R), Submodule.span R (Set.range G) = V ∧
    (∀ s β, (G s).coeff β ∈ O) ∧ (∀ s, mo.Monic (G s)) ∧
      Function.Injective fun s => mo.degree (G s)

/-- **Towers and monic triangular bases.** There are monomial orders increasing on the variables;
the lower unitriangular matrices are the points of a tower; the points of a tower whose first `r`
coordinates vanish are the points of a tower of length `e`; integral lower unitriangular
substitutions keep integral monic triangular bases; and the span of a set of bounded total degree
has an integral monic triangular basis. -/
def TowersAndMonicBases : Prop :=
  (∀ m, ∃ mo : MonomialOrder.{0, 0} (Fin m), IsIncreasingOnVariables mo) ∧
  (∀ (κ : Type u) [Field κ] (m : ℕ), ∃ (n : ℕ) (T : UnipotentTower κ m n),
    ∀ (R : Type u) [CommRing R] [Algebra κ R], T.points R = {g | IsLowerUnitriangular g}) ∧
  (∀ (κ : Type u) [Field κ] (m r e : ℕ) (T : UnipotentTower κ m (r + e)),
    ∃ T' : UnipotentTower κ m e, ∀ (R : Type u) [CommRing R] [Algebra κ R],
      T'.points R = {g ∈ T.points R | ∀ l, aeval (entries g) (T.ξ (Fin.castAdd e l)) = 0}) ∧
  (∀ (m : ℕ) (mo : MonomialOrder.{0, 0} (Fin m)), IsIncreasingOnVariables mo →
    ∀ (R : Type u) [Field R] (O : Subring R) (V : Submodule R (MvPolynomial (Fin m) R))
      (g : Matrix (Fin m) (Fin m) R), IsLowerUnitriangular g → (∀ a l, g a l ∈ O) →
      HasMonicTriangularBasisOver mo O V →
      HasMonicTriangularBasisOver mo O (V.map (linearSubst g).toLinearMap)) ∧
  ∀ (m : ℕ) (mo : MonomialOrder.{0, 0} (Fin m)) (κ R : Type u) [Field κ] [Field R] (φ : κ →+* R)
    (O : Subring R) (J : Set (MvPolynomial (Fin m) κ)), BoundedTotalDegree J →
    (∀ x, φ x ∈ O) → HasMonicTriangularBasisOver mo O (spanMap φ J)

/-- **A character vanishing on the stabilizer.** For a wound set `J` of bounded total degree and a
tower of positive length, there is a character of the tower, not identically zero, which vanishes
on the points stabilizing the span of `J` and is integral at the points carrying the span of `J`
to a space with an integral monic triangular basis. -/
def CharacterVanishingOnStabilizer : Prop :=
  ∀ (κ : Type u) [Field κ] (m n : ℕ) (T : UnipotentTower κ m n)
    (J : Set (MvPolynomial (Fin m) κ)) (mo : MonomialOrder.{0, 0} (Fin m)),
    IsIncreasingOnVariables mo → 0 < n → BoundedTotalDegree J → IsWound J →
    ∃ c : MvPolynomial (Fin m × Fin m) κ, T.IsCharacter c ∧ aeval (entries T.S) c ≠ 0 ∧
      (∀ (R : Type u) [CommRing R] [Algebra κ R], ∀ g ∈ T.points R,
        Stabilizes (algebraMap κ R) J g → aeval (entries g) c = 0) ∧
      ∀ (R : Type u) [Field R] [Algebra κ R] (O : Subring R), (∀ x, algebraMap κ R x ∈ O) →
        ∀ g ∈ T.points R, HasMonicTriangularBasisOver mo O
          ((spanMap (algebraMap κ R) J).map (linearSubst g).toLinearMap) →
          aeval (entries g) c ∈ O

end Bases

section Bound

variable (p : ℕ)

/-- **Wound transporters are bounded.** Let `u` be a `p`-basis of `κ` and `J` a wound set of
polynomials of bounded total degree over `κ`. Let `E` be a field with a rank one valuation `v` in
which every value is the value of an element with all `p`-power roots, and `φ₁ φ₂ : κ → E` ring
maps of absolute value `1` on nonzero elements such that `φ₁ ∘ u`, extended by some `b`, is an
orthonormal `p`-basis of `E`. Then every lower unitriangular matrix over `E` whose linear
substitution carries the span of `φ₁ J` onto the span of `φ₂ J` has entries of absolute value at
most `1`. -/
def UnitriangularNormLeOneOfWound [Fact p.Prime] : Prop :=
  ∀ (κ : Type u) [Field κ] [CharP κ p] (j m : ℕ) (u : Fin j → κ)
    (J : Set (MvPolynomial (Fin m) κ)), IsAbsolutePBasis p u → BoundedTotalDegree J → IsWound J →
  ∀ (E : Type u) [Field E] [CharP E p] (v : Valuation E ℝ≥0),
    (∀ r : ℝ≥0, ∃ x : E, v x = r ∧ ∀ e : ℕ, ∃ y, y ^ p ^ e = x) →
  ∀ (φ₁ φ₂ : κ →+* E) (e : ℕ) (b : Fin e → E), (∀ x, x ≠ 0 → v (φ₁ x) = 1 ∧ v (φ₂ x) = 1) →
    IsOrthonormalPBasis p v (Sum.elim (fun s => φ₁ (u s)) b) →
  ∀ τ : Matrix (Fin m) (Fin m) E, IsLowerUnitriangular τ →
    (spanMap φ₁ J).map (linearSubst τ).toLinearMap = spanMap φ₂ J → ∀ a l, v (τ a l) ≤ 1

variable {p}

/-- **Integral values of additive polynomials.** Let `α` be integral and suppose that the
principal part of the additive polynomial of `α` keeps the size: its value at `y` is at least
`v (y l) ^ p ^ d l` for every `l`. If the additive polynomial is integral at `y`, so is `y`. -/
theorem valuation_le_one_of_additivePolyEval {κ E : Type*} [Field κ] [Field E] [Algebra κ E]
    {v : Valuation E ℝ≥0} (hp : 1 < p) {r : ℕ} (d : Fin r → ℕ) (α : Fin r → ℕ → κ)
    (hα : ∀ c, v (algebraMap κ E c) ≤ 1)
    (hprin : ∀ (y : Fin r → E) (l : Fin r),
      v (y l) ^ p ^ d l ≤ v (∑ l, algebraMap κ E (α l (d l)) * y l ^ p ^ d l))
    (y : Fin r → E) (hy : v (additivePolyEval p d α y) ≤ 1) (l : Fin r) : v (y l) ≤ 1 := by
  by_contra hl
  rw [not_le] at hl
  obtain ⟨l₀, -, hl₀⟩ := Finset.exists_max_image Finset.univ (fun l => v (y l) ^ p ^ d l)
    ⟨l, Finset.mem_univ l⟩
  set M := v (y l₀) ^ p ^ d l₀ with hM
  have hM1 : 1 < M := by
    have hpd : p ^ d l ≠ 0 := (pow_pos (by omega : 0 < p) _).ne'
    refine hl.trans_le ((le_self_pow₀ hl.le hpd).trans ?_)
    exact hl₀ l (Finset.mem_univ l)
  -- The lower part is below `M`.
  have hlow : v (∑ l, ∑ i ∈ Finset.range (d l), algebraMap κ E (α l i) * y l ^ p ^ i) < M := by
    refine Valuation.map_sum_lt v (zero_lt_one.trans hM1).ne' fun l _ => ?_
    refine Valuation.map_sum_lt v (zero_lt_one.trans hM1).ne' fun i hi => ?_
    rw [map_mul, map_pow]
    refine (mul_le_of_le_one_left (by positivity) (hα _)).trans_lt ?_
    by_cases hyl : v (y l) ≤ 1
    · exact (pow_le_one₀ (by positivity) hyl).trans_lt hM1
    · rw [not_le] at hyl
      exact (pow_lt_pow_right₀ hyl (Nat.pow_lt_pow_right hp (Finset.mem_range.mp hi))).trans_le
        (hl₀ l (Finset.mem_univ l))
  have hprin' := hprin y l₀
  have hsplit : additivePolyEval p d α y =
      (∑ l, ∑ i ∈ Finset.range (d l), algebraMap κ E (α l i) * y l ^ p ^ i) +
        ∑ l, algebraMap κ E (α l (d l)) * y l ^ p ^ d l := by
    rw [additivePolyEval, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_range_succ _ _
  rw [hsplit, Valuation.map_add_eq_of_lt_right v (hlow.trans_le hprin')] at hy
  exact absurd (hy.trans_lt hM1) (not_lt.mpr hprin')

/-- A polynomial with coefficients from `κ`, evaluated at integral elements, is integral. -/
theorem aeval_mem_of_forall_mem {κ E : Type*} [Field κ] [CommRing E] [Algebra κ E]
    {O : Subring E} (hO : ∀ c, algebraMap κ E c ∈ O) {n : ℕ} (x : Fin n → E) (hx : ∀ i, x i ∈ O)
    (P : MvPolynomial (Fin n) κ) : aeval x P ∈ O := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [aeval_C]; exact hO c
  | add P Q hP hQ => rw [map_add]; exact add_mem hP hQ
  | mul_X P i hP => rw [map_mul, aeval_X]; exact mul_mem hP (hx i)

theorem mul_mem_of_forall_mem {E : Type*} [CommRing E] {O : Subring E} {m : ℕ}
    {g h : Matrix (Fin m) (Fin m) E} (hg : ∀ a l, g a l ∈ O) (hh : ∀ a l, h a l ∈ O) (a l : Fin m) :
    (g * h) a l ∈ O := by
  rw [Matrix.mul_apply]
  exact sum_mem fun k _ => mul_mem (hg a k) (hh k l)

/-- The adjugate of an integral matrix is integral. -/
theorem adjugate_mem_of_forall_mem {E : Type*} [CommRing E] {O : Subring E} {m : ℕ}
    {g : Matrix (Fin m) (Fin m) E} (hg : ∀ a l, g a l ∈ O) (a l : Fin m) :
    g.adjugate a l ∈ O := by
  have hmap : g = O.subtype.mapMatrix (Matrix.of fun a l => (⟨g a l, hg a l⟩ : O)) := by
    ext a l
    rfl
  rw [hmap, ← RingHom.map_adjugate O.subtype]
  exact SetLike.coe_mem _

/-- **Wound transporters are bounded, from the inputs.** The bound follows from the towers and
monic triangular bases, the character vanishing on the stabilizer, the character splitting and
the size of anisotropic principal parts, by induction on the length of a tower containing the
transporter. -/
theorem unitriangularNormLeOneOfWound_of_inputs [Fact p.Prime]
    (hT : TowersAndMonicBases.{u}) (hC : CharacterVanishingOnStabilizer.{u})
    (hS : CharacterSplitting.{u} p) (hN : AnisotropicNormPreserving.{u} p) :
    UnitriangularNormLeOneOfWound.{u} p := by
  intro κ _ _ j m u J hu hJ hW E _ _ v _ φ₁ φ₂ e b hφ hob τ hτ hV
  let : Algebra κ E := φ₁.toAlgebra
  obtain ⟨hmo, hfull, hsub, hsubst, hexist⟩ := hT
  obtain ⟨mo, hmo⟩ := hmo m
  have hle : ∀ (ψ : κ →+* E), (∀ x, x ≠ 0 → v (ψ x) = 1) → ∀ c, ψ c ∈ v.integer := by
    intro ψ hψ c
    by_cases hc : c = 0
    · rw [hc, map_zero]; exact zero_mem _
    · exact (hψ c hc).le
  have hO : ∀ c, algebraMap κ E c ∈ v.integer := hle φ₁ fun x hx => (hφ x hx).1
  have claim : ∀ (n : ℕ) (T : UnipotentTower κ m n), ∀ g ∈ T.points E,
      HasMonicTriangularBasisOver mo v.integer
        ((spanMap (algebraMap κ E) J).map (linearSubst g).toLinearMap) →
      ∀ a l, g a l ∈ v.integer := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro T g hg hI
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · obtain ⟨x, rfl⟩ := hg
      exact fun a l => aeval_mem_of_forall_mem hO x (fun i => i.elim0) _
    obtain ⟨c, hcT, hc0, -, hcI⟩ := hC κ m n T J mo hmo hn hJ hW
    have hcg := hcI E v.integer hO g hg hI
    obtain ⟨r, e', T', d, α, hr, hre, hα, hchar, hsplit⟩ := hS κ m n T c hcT hc0
    obtain ⟨hpts, hval⟩ := hsplit E
    -- The first `r` coordinates of `g` are integral.
    set y : Fin r → E := fun l => aeval (entries g) (T'.ξ (Fin.castAdd e' l)) with hydef
    have hy : ∀ l, y l ∈ v.integer := by
      refine valuation_le_one_of_additivePolyEval (Fact.out : p.Prime).one_lt d α hO ?_ y ?_
      · exact hN κ j r u d α hu hα E v φ₁ e b (fun x hx => (hφ x hx).1) hob
      · rw [← hval g hg]; exact hcg
    -- The integral point `σ` with coordinates `(y, 0)` and its inverse `σ₂`.
    set x : Fin (r + e') → E := Fin.append y 0 with hxdef
    have hx : ∀ i, x i ∈ v.integer := fun i => Fin.addCases
      (fun l => by rw [hxdef, Fin.append_left]; exact hy l)
      (fun k => by rw [hxdef, Fin.append_right]; exact zero_mem _) i
    set σ := T'.S.map (aeval x) with hσdef
    have hσO : ∀ a l, σ a l ∈ v.integer := fun a l => aeval_mem_of_forall_mem hO x hx _
    have hσT : σ ∈ T.points E := hpts ▸ ⟨x, rfl⟩
    obtain ⟨x', hx', -⟩ := T'.inv E x
    set σ₂ := T'.S.map (aeval x') with hσ₂def
    have hσ₂T : σ₂ ∈ T.points E := hpts ▸ ⟨x', rfl⟩
    have hσ₂adj : σ₂ = σ.adjugate := by
      calc σ₂ = (σ.adjugate * σ) * σ₂ := by
            rw [Matrix.adjugate_mul, (UnipotentTower.isLowerUnitriangular_of_mem_points
              hσT).det_eq_one, one_smul, one_mul]
        _ = σ.adjugate := by rw [mul_assoc, hx', mul_one]
    have hσ₂O : ∀ a l, σ₂ a l ∈ v.integer := hσ₂adj ▸ adjugate_mem_of_forall_mem hσO
    -- The product `g * σ₂` lies in the subtower where the first `r` coordinates vanish.
    have hgσ : g * σ₂ ∈ T'.points E := UnipotentTower.mul_mem_points (hpts.symm ▸ hg)
      ⟨x', rfl⟩
    have hξ : ∀ l, aeval (entries (g * σ₂)) (T'.ξ (Fin.castAdd e' l)) = 0 := by
      intro l
      have h1 := hchar l E g hg σ₂ hσ₂T
      have h2 := hchar l E σ hσT σ₂ hσ₂T
      rw [hx', (hchar l).aeval_one hσT hσ₂T hx'] at h2
      have h3 : aeval (entries σ) (T'.ξ (Fin.castAdd e' l)) = y l := by
        rw [hσdef, UnipotentTower.aeval_entries_ξ, hxdef, Fin.append_left]
      rw [h1]
      rw [h3] at h2
      exact h2.symm
    obtain ⟨T'', hT''⟩ := hsub κ m r e' T'
    have hgT'' : g * σ₂ ∈ T''.points E := by
      rw [hT'' E]
      exact ⟨hgσ, hξ⟩
    have hI' : HasMonicTriangularBasisOver mo v.integer
        ((spanMap (algebraMap κ E) J).map (linearSubst (g * σ₂)).toLinearMap) := by
      rw [linearSubst_mul, AlgHom.comp_toLinearMap, Submodule.map_comp]
      exact hsubst m mo hmo E v.integer _ σ₂
        (UnipotentTower.isLowerUnitriangular_of_mem_points hσ₂T) hσ₂O hI
    have hgO := ih e' (by omega) T'' (g * σ₂) hgT'' hI'
    have hge : g = (g * σ₂) * σ := by rw [mul_assoc, mul_eq_one_comm.mp hx', mul_one]
    rw [hge]
    exact mul_mem_of_forall_mem hgO hσO
  obtain ⟨n, T, hTpts⟩ := hfull κ m
  have hτT : τ ∈ T.points E := by rw [hTpts E]; exact hτ
  have hI : HasMonicTriangularBasisOver mo v.integer
      ((spanMap (algebraMap κ E) J).map (linearSubst τ).toLinearMap) := by
    change HasMonicTriangularBasisOver mo v.integer
      ((spanMap φ₁ J).map (linearSubst τ).toLinearMap)
    rw [hV]
    exact hexist m mo κ E φ₂ v.integer J hJ (hle φ₂ fun x hx => (hφ x hx).2)
  exact fun a l => claim n T τ hτT hI a l

end Bound

end Wound

end Singularity
