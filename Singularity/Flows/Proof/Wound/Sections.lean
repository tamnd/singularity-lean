/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Wound.NormalForm
import Singularity.Flows.Proof.Wound.Towers

/-!
# Wound transporters: towers from sections of characters

This file is part of item F32b-B of the plan for the proof of Statement F (issue #1434). It provides the tools for the proof of the input `Singularity.Wound.CharacterSplitting`.

* Additive polynomials are additive (`Singularity.Wound.additivePolyEval_add`), and a polynomial in one variable that is additive is a sum `∑ i ≤ D, a i * X ^ p ^ i` (`Singularity.Wound.exists_eq_sum_X_pow_of_additive`). The proof reads the Hasse derivatives off the Taylor expansion `f (X + t) = f X + f t`: every binomial coefficient `choose k i` with `0 < i < k` vanishes modulo `p` at a degree `k` of `f`, so `k` is a power of `p`.
* The points of a tower contain `1` and inverses, and a character vanishes at `1` and changes sign at inverses.
* A section of characters `χ` of a tower `T` is a matrix `Q` of polynomials in `s` variables whose values are points of `T` at which `χ` takes the given values, with `Q 0 = 1` (`Singularity.Wound.UnipotentTower.IsSection`). If moreover the points of `T` where `χ` vanishes are the points of a tower `K` of length `e`, the matrices `Q y * K.S w` are the points of a tower of length `s + e` with the same points as `T`, whose first `s` coordinates are the characters `χ` (`Singularity.Wound.UnipotentTower.build`). Every point `g` of `T` is `Q (χ g) * h` with `h = Q (χ g)⁻¹ * g` a point of `K`, which gives the remaining coordinates.

## Main results

* `Singularity.Wound.exists_eq_sum_X_pow_of_additive`: additive polynomials in one variable.
* `Singularity.Wound.UnipotentTower.build_points` and `Singularity.Wound.UnipotentTower.build_ξ_castAdd`: the tower built from a section of characters.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity

namespace Wound

section Additive

open Polynomial

/-- An additive polynomial commutes with algebra maps. -/
theorem map_additivePolyEval {p : ℕ} {κ A B : Type*} [Field κ] [CommRing A] [CommRing B]
    [Algebra κ A] [Algebra κ B] (φ : A →ₐ[κ] B) {r : ℕ} (d : Fin r → ℕ) (α : Fin r → ℕ → κ)
    (y : Fin r → A) : φ (additivePolyEval p d α y) = additivePolyEval p d α fun l => φ (y l) := by
  simp only [additivePolyEval, map_sum, map_mul, map_pow, AlgHom.commutes]

variable {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]

/-- An additive polynomial is additive. -/
theorem additivePolyEval_add {R : Type*} [CommRing R] [Algebra κ R] {r : ℕ} (d : Fin r → ℕ)
    (α : Fin r → ℕ → κ) (y z : Fin r → R) :
    additivePolyEval p d α (y + z) = additivePolyEval p d α y + additivePolyEval p d α z := by
  rw [additivePolyEval, additivePolyEval, additivePolyEval, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.add_apply, add_pow_char_pow_of_algebra κ, mul_add]

theorem additivePolyEval_sub {R : Type*} [CommRing R] [Algebra κ R] {r : ℕ} (d : Fin r → ℕ)
    (α : Fin r → ℕ → κ) (y z : Fin r → R) :
    additivePolyEval p d α (y - z) = additivePolyEval p d α y - additivePolyEval p d α z := by
  rw [eq_sub_iff_add_eq, ← additivePolyEval_add, sub_add_cancel]

/-- **Additive polynomials in one variable.** A polynomial `f` over a field of characteristic `p`
with `f (X + t) = f X + f t` is a sum `∑ i ≤ D, a i * X ^ p ^ i`. -/
theorem exists_eq_sum_X_pow_of_additive (f : κ[X])
    (hf : aeval (X + C X : κ[X][X]) f = aeval (X : κ[X][X]) f + aeval (C X : κ[X][X]) f) :
    ∃ (D : ℕ) (a : ℕ → κ), f = ∑ i ∈ Finset.range (D + 1), C (a i) * X ^ p ^ i := by
  have hp : p.Prime := Fact.out
  set g : κ[X][X] := f.map (algebraMap κ κ[X]) with hg
  have hcomp : ∀ q : κ[X][X], aeval q f = g.comp q := fun q => by
    rw [comp_eq_aeval, hg, aeval_map_algebraMap]
  have hgX : g.eval X = f := by
    rw [hg, eval_map, algebraMap_eq, eval₂_C_X]
  have htay : taylor (X : κ[X]) g = g + C f := by
    rw [taylor_apply, ← hcomp, hf, hcomp, hcomp, comp_X, comp_C, hgX]
  -- The coefficients of the Taylor expansion are the Hasse derivatives.
  have hhasse : ∀ n, hasseDeriv n f = (g + C f).coeff n := fun n => by
    rw [← htay, taylor_coeff, hg, hasseDeriv_map, eval_map, algebraMap_eq, eval₂_C_X]
  have h0 : f.coeff 0 = 0 := by
    have h := hhasse 0
    rw [hasseDeriv_zero, LinearMap.id_apply, coeff_add, coeff_C_zero, hg, coeff_map,
      algebraMap_eq] at h
    have h' : C (f.coeff 0) = 0 := by linear_combination -h
    exact C_eq_zero.mp h'
  have hchoose : ∀ n j, 1 ≤ n → 1 ≤ j → ((j + n).choose n : κ) * f.coeff (j + n) = 0 := by
    intro n j hn hj
    have h := congrArg (fun q => q.coeff j) (hhasse n)
    simp only [hasseDeriv_coeff, coeff_add, coeff_C, hg, coeff_map, algebraMap_eq] at h
    rw [h]
    simp [show j ≠ 0 by omega, show n ≠ 0 by omega]
  have hk : ∀ k, f.coeff k ≠ 0 → ∃ i, k = p ^ i := by
    intro k hk
    have hk0 : 0 < k := Nat.pos_of_ne_zero fun h => hk (h ▸ h0)
    refine ⟨multiplicity p k, Choose.eq_pow_multiplicity_of_choose_modEq_zero_nat hk0 ?_⟩
    intro i hi
    rw [Finset.mem_Icc] at hi
    have h := hchoose i (k - i) hi.1 (by omega)
    rw [Nat.sub_add_cancel (by omega)] at h
    rw [Nat.modEq_zero_iff_dvd, ← CharP.cast_eq_zero_iff κ p]
    exact (mul_eq_zero.mp h).resolve_right hk
  refine ⟨f.natDegree, fun i => f.coeff (p ^ i), ?_⟩
  ext n
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases hn : f.coeff n = 0
  · rw [hn]
    exact (Finset.sum_eq_zero fun i _ => ite_eq_right_iff.mpr fun h => h ▸ hn).symm
  obtain ⟨j, rfl⟩ := hk n hn
  have hj : j ∈ Finset.range (f.natDegree + 1) := Finset.mem_range.mpr
    (Nat.lt_succ_of_le ((Nat.lt_pow_self hp.one_lt).le.trans (le_natDegree_of_ne_zero hn)))
  rw [Finset.sum_eq_single j (fun i _ hij => ite_eq_right_iff.mpr fun h =>
    absurd (Nat.pow_right_injective hp.two_le h).symm hij) (fun h => absurd hj h),
    ite_eq_left rfl]

end Additive

open MvPolynomial

section Tower

variable {κ : Type u} [Field κ] {m n : ℕ}

/-- The matrix of the variables `X (a, b)`. -/
noncomputable def varMatrix (κ : Type u) [Field κ] (m : ℕ) :
    Matrix (Fin m) (Fin m) (MvPolynomial (Fin m × Fin m) κ) :=
  Matrix.of fun a b => X (a, b)

theorem varMatrix_map {R : Type*} [CommRing R] [Algebra κ R] (g : Matrix (Fin m) (Fin m) R) :
    (varMatrix κ m).map (aeval (entries g)) = g := by
  ext a b
  simp [varMatrix, entries]

/-- Evaluating a polynomial in the entries commutes with algebra maps. -/
theorem aeval_entries_map {A B : Type*} [CommRing A] [CommRing B] [Algebra κ A] [Algebra κ B]
    (φ : A →ₐ[κ] B) (g : Matrix (Fin m) (Fin m) A) (c : MvPolynomial (Fin m × Fin m) κ) :
    φ (aeval (entries g) c) = aeval (entries (g.map φ)) c := by
  rw [comp_aeval_apply]
  rfl

/-- Substituting twice is substituting once. -/
theorem map_aeval_map_aeval {σ τ : Type*} {R : Type*} [CommRing R] [Algebra κ R]
    (M : Matrix (Fin m) (Fin m) (MvPolynomial σ κ)) (v : σ → MvPolynomial τ κ) (x : τ → R) :
    (M.map (aeval v)).map (aeval x) = M.map (aeval fun i => aeval x (v i)) := by
  rw [Matrix.map_map]
  congr 1
  funext q
  exact comp_aeval_apply v (aeval x) q

/-- Ring maps commute with inverses of lower unitriangular matrices. -/
theorem map_inv_of_isLowerUnitriangular {A B : Type*} [CommRing A] [CommRing B] {F : Type*}
    [FunLike F A B] [RingHomClass F A B] (f : F) {M : Matrix (Fin m) (Fin m) A}
    (hM : IsLowerUnitriangular M) : (M.map f)⁻¹ = M⁻¹.map f :=
  Matrix.inv_eq_left_inv (by
    rw [← Matrix.map_mul, hM.inv_mul]
    exact Matrix.map_one _ (map_zero f) (map_one f))

/-- A matrix of polynomials equal to `1` at `0` over `κ` is `1` at `0` over every algebra. -/
theorem map_aeval_zero_eq_one {σ : Type*} {M : Matrix (Fin m) (Fin m) (MvPolynomial σ κ)}
    (hM : M.map (aeval (0 : σ → κ)) = 1) (R : Type*) [CommRing R] [Algebra κ R] :
    M.map (aeval (0 : σ → R)) = 1 := by
  have h : M.map (aeval (0 : σ → R)) = (M.map (aeval (0 : σ → κ))).map (algebraMap κ R) := by
    ext a b
    simp [aeval_zero]
  rw [h, hM]
  exact Matrix.map_one _ (map_zero _) (map_one _)

namespace UnipotentTower

section Points

variable (T : UnipotentTower κ m n) {R : Type u} [CommRing R] [Algebra κ R]

theorem one_mem_points : (1 : Matrix (Fin m) (Fin m) R) ∈ T.points R :=
  ⟨0, map_aeval_zero_eq_one T.map_zero R⟩

theorem inv_mem_points {g : Matrix (Fin m) (Fin m) R} (hg : g ∈ T.points R) :
    g⁻¹ ∈ T.points R := by
  obtain ⟨x, rfl⟩ := hg
  obtain ⟨y, hy, -⟩ := T.inv R x
  rw [Matrix.inv_eq_right_inv hy]
  exact ⟨y, rfl⟩

variable {T}

/-- A character vanishes at `1`. -/
theorem IsCharacter.aeval_one_eq_zero {c : MvPolynomial (Fin m × Fin m) κ} (hc : T.IsCharacter c) :
    aeval (entries (1 : Matrix (Fin m) (Fin m) R)) c = 0 := by
  have h := hc R 1 T.one_mem_points 1 T.one_mem_points
  rw [mul_one] at h
  exact left_eq_add.mp h

/-- A character changes sign at inverses. -/
theorem IsCharacter.aeval_inv {c : MvPolynomial (Fin m × Fin m) κ} (hc : T.IsCharacter c)
    {g : Matrix (Fin m) (Fin m) R} (hg : g ∈ T.points R) :
    aeval (entries g⁻¹) c = -aeval (entries g) c := by
  have h := hc R g hg g⁻¹ (T.inv_mem_points hg)
  rw [(isLowerUnitriangular_of_mem_points hg).mul_inv, hc.aeval_one_eq_zero] at h
  linear_combination -h

end Points

section Cast

variable {n' : ℕ}

/-- A tower of length `n` as a tower of length `n'`, for `n = n'`. -/
def cast (T : UnipotentTower κ m n) (h : n = n') : UnipotentTower κ m n' := h ▸ T

theorem cast_points (T : UnipotentTower κ m n) (h : n = n') (R : Type u) [CommRing R]
    [Algebra κ R] : (T.cast h).points R = T.points R := by
  subst h
  rfl

theorem cast_ξ (T : UnipotentTower κ m n) (h : n = n') (i : Fin n') :
    (T.cast h).ξ i = T.ξ (Fin.cast h.symm i) := by
  subst h
  rfl

end Cast

section Build

variable {s e : ℕ}

/-- **Sections of characters.** The matrix `Q` of polynomials in `s` variables is a section of
`χ` in `T`: its values are points of `T` at which `χ` takes the given values, and `Q 0 = 1`. -/
structure IsSection (T : UnipotentTower κ m n) (χ : Fin s → MvPolynomial (Fin m × Fin m) κ)
    (Q : Matrix (Fin m) (Fin m) (MvPolynomial (Fin s) κ)) : Prop where
  mem : ∀ (R : Type u) [CommRing R] [Algebra κ R] (y : Fin s → R), Q.map (aeval y) ∈ T.points R
  aeval_χ : ∀ (R : Type u) [CommRing R] [Algebra κ R] (y : Fin s → R) (l : Fin s),
    aeval (entries (Q.map (aeval y))) (χ l) = y l
  map_zero : Q.map (aeval (0 : Fin s → κ)) = 1

theorem map_aeval_X {σ : Type*} (M : Matrix (Fin m) (Fin m) (MvPolynomial σ κ)) :
    M.map (aeval X) = M := by
  ext a b
  simp

theorem IsSection.isLowerUnitriangular {T : UnipotentTower κ m n}
    {χ : Fin s → MvPolynomial (Fin m × Fin m) κ} {Q : Matrix (Fin m) (Fin m) (MvPolynomial (Fin s) κ)}
    (hQ : T.IsSection χ Q) : IsLowerUnitriangular Q := by
  have h := isLowerUnitriangular_of_mem_points (hQ.mem _ (X : Fin s → MvPolynomial (Fin s) κ))
  rwa [map_aeval_X] at h

/-- The values of the characters `χ` at a matrix. -/
noncomputable def values (χ : Fin s → MvPolynomial (Fin m × Fin m) κ) {R : Type u} [CommRing R]
    [Algebra κ R] (g : Matrix (Fin m) (Fin m) R) : Fin s → R :=
  fun l => aeval (entries g) (χ l)

/-- The remaining coordinates: the coordinates in `K` of `Q (χ g)⁻¹ * g`. -/
noncomputable def restCoord (χ : Fin s → MvPolynomial (Fin m × Fin m) κ)
    (Q : Matrix (Fin m) (Fin m) (MvPolynomial (Fin s) κ)) (K : UnipotentTower κ m e) (j : Fin e) :
    MvPolynomial (Fin m × Fin m) κ :=
  aeval (entries ((Q.map (aeval χ))⁻¹ * varMatrix κ m)) (K.ξ j)

/-- The generic point of the tower built from a section: `Q y * K.S w`. -/
noncomputable def buildS (Q : Matrix (Fin m) (Fin m) (MvPolynomial (Fin s) κ))
    (K : UnipotentTower κ m e) : Matrix (Fin m) (Fin m) (MvPolynomial (Fin (s + e)) κ) :=
  Q.map (rename (Fin.castAdd e)) * K.S.map (rename (Fin.natAdd s))

/-- The coordinates of the tower built from a section: `χ`, then the remaining coordinates. -/
noncomputable def buildξ (χ : Fin s → MvPolynomial (Fin m × Fin m) κ)
    (Q : Matrix (Fin m) (Fin m) (MvPolynomial (Fin s) κ)) (K : UnipotentTower κ m e) :
    Fin (s + e) → MvPolynomial (Fin m × Fin m) κ :=
  Fin.append χ (restCoord χ Q K)

variable {T : UnipotentTower κ m n} {χ : Fin s → MvPolynomial (Fin m × Fin m) κ}
  {Q : Matrix (Fin m) (Fin m) (MvPolynomial (Fin s) κ)} {K : UnipotentTower κ m e}
  {R : Type u} [CommRing R] [Algebra κ R]

theorem aeval_restCoord (hQ : T.IsSection χ Q) (g : Matrix (Fin m) (Fin m) R) (j : Fin e) :
    aeval (entries g) (restCoord χ Q K j) =
      aeval (entries ((Q.map (aeval (values χ g)))⁻¹ * g)) (K.ξ j) := by
  have hu : IsLowerUnitriangular (Q.map (aeval χ)) := hQ.isLowerUnitriangular.map (aeval χ).toRingHom
  rw [restCoord, aeval_entries_map, Matrix.map_mul,
    ← map_inv_of_isLowerUnitriangular (aeval (entries g)) hu, map_aeval_map_aeval, varMatrix_map]
  rfl

theorem buildS_map_aeval (x : Fin (s + e) → R) :
    (buildS Q K).map (aeval x) =
      Q.map (aeval fun l => x (Fin.castAdd e l)) * K.S.map (aeval fun j => x (Fin.natAdd s j)) := by
  rw [buildS, Matrix.map_mul, Matrix.map_map, Matrix.map_map]
  congr 2 <;> funext q <;> exact aeval_rename _ _ _

/-- Points of `K` are points of `T` where `χ` vanishes. -/
theorem mem_of_mem_kernel
    (hK : ∀ (R : Type u) [CommRing R] [Algebra κ R],
      K.points R = {g ∈ T.points R | ∀ l, aeval (entries g) (χ l) = 0})
    {h : Matrix (Fin m) (Fin m) R} (hh : h ∈ K.points R) :
    h ∈ T.points R ∧ ∀ l, aeval (entries h) (χ l) = 0 := by
  rw [hK R] at hh
  exact hh

theorem buildS_mem (hQ : T.IsSection χ Q)
    (hK : ∀ (R : Type u) [CommRing R] [Algebra κ R],
      K.points R = {g ∈ T.points R | ∀ l, aeval (entries g) (χ l) = 0})
    (x : Fin (s + e) → R) : (buildS Q K).map (aeval x) ∈ T.points R := by
  rw [buildS_map_aeval]
  exact mul_mem_points (hQ.mem R _) (mem_of_mem_kernel hK ⟨_, rfl⟩).1

theorem values_buildS (hQ : T.IsSection χ Q) (hχ : ∀ l, T.IsCharacter (χ l))
    (hK : ∀ (R : Type u) [CommRing R] [Algebra κ R],
      K.points R = {g ∈ T.points R | ∀ l, aeval (entries g) (χ l) = 0})
    (x : Fin (s + e) → R) (l : Fin s) :
    aeval (entries ((buildS Q K).map (aeval x))) (χ l) = x (Fin.castAdd e l) := by
  have hk := mem_of_mem_kernel hK (R := R) ⟨fun j => x (Fin.natAdd s j), rfl⟩
  rw [buildS_map_aeval, hχ l R _ (hQ.mem R _) _ hk.1, hQ.aeval_χ, hk.2, add_zero]

theorem buildS_map_aeval_of_eq_zero (hQ : T.IsSection χ Q) {x : Fin (s + e) → R}
    (hx : ∀ l, x (Fin.castAdd e l) = 0) :
    (buildS Q K).map (aeval x) = K.S.map (aeval fun j => x (Fin.natAdd s j)) := by
  rw [buildS_map_aeval, show (fun l => x (Fin.castAdd e l)) = 0 from funext hx,
    map_aeval_zero_eq_one hQ.map_zero R, one_mul]

theorem buildS_map_aeval_append_zero (hQ : T.IsSection χ Q) (w : Fin e → R) :
    (buildS Q K).map (aeval (Fin.append (0 : Fin s → R) w)) = K.S.map (aeval w) := by
  rw [buildS_map_aeval_of_eq_zero hQ fun l => by rw [Fin.append_left]; rfl,
    show (fun j => Fin.append (0 : Fin s → R) w (Fin.natAdd s j)) = w from
      funext fun j => Fin.append_right _ _ _]

theorem aeval_buildξ (hQ : T.IsSection χ Q) (hχ : ∀ l, T.IsCharacter (χ l))
    (hK : ∀ (R : Type u) [CommRing R] [Algebra κ R],
      K.points R = {g ∈ T.points R | ∀ l, aeval (entries g) (χ l) = 0})
    (x : Fin (s + e) → R) (i : Fin (s + e)) :
    aeval (entries ((buildS Q K).map (aeval x))) (buildξ χ Q K i) = x i := by
  induction i using Fin.addCases with
  | left l => rw [buildξ, Fin.append_left, values_buildS hQ hχ hK]
  | right j =>
    rw [buildξ, Fin.append_right, aeval_restCoord hQ,
      show values χ ((buildS Q K).map (aeval x)) = fun l => x (Fin.castAdd e l) from
        funext fun l => values_buildS hQ hχ hK x l,
      buildS_map_aeval, ← mul_assoc,
      (isLowerUnitriangular_of_mem_points (hQ.mem R _)).inv_mul, one_mul, aeval_entries_ξ]

/-- Every point of `T` is a value of the generic point built from the section, at its
coordinates. -/
theorem buildS_map_aeval_buildξ (hQ : T.IsSection χ Q) (hχ : ∀ l, T.IsCharacter (χ l))
    (hK : ∀ (R : Type u) [CommRing R] [Algebra κ R],
      K.points R = {g ∈ T.points R | ∀ l, aeval (entries g) (χ l) = 0})
    {g : Matrix (Fin m) (Fin m) R} (hg : g ∈ T.points R) :
    (buildS Q K).map (aeval fun i => aeval (entries g) (buildξ χ Q K i)) = g := by
  set y := values χ g with hy
  have hQy := hQ.mem R y
  have hh : (Q.map (aeval y))⁻¹ * g ∈ K.points R := by
    rw [hK R]
    refine ⟨mul_mem_points (inv_mem_points T hQy) hg, fun l => ?_⟩
    rw [hχ l R _ (inv_mem_points T hQy) _ hg, (hχ l).aeval_inv hQy, hQ.aeval_χ]
    exact neg_add_cancel _
  obtain ⟨w, hw⟩ := hh
  replace hw : K.S.map (aeval w) = (Q.map (aeval y))⁻¹ * g := hw
  have h1 : (fun l => aeval (entries g) (buildξ χ Q K (Fin.castAdd e l))) = y :=
    funext fun l => by rw [buildξ, Fin.append_left]; rfl
  have h2 : (fun j => aeval (entries g) (buildξ χ Q K (Fin.natAdd s j))) = w :=
    funext fun j => by
      rw [buildξ, Fin.append_right, aeval_restCoord hQ, ← hy, ← hw, aeval_entries_ξ]
  rw [buildS_map_aeval, h1, h2, hw, ← mul_assoc, (isLowerUnitriangular_of_mem_points hQy).mul_inv,
    one_mul]

/-- **The tower built from a section.** If `Q` is a section of the characters `χ` of `T` and the
points of `T` where `χ` vanishes are the points of `K`, the matrices `Q y * K.S w` are the points
of a tower whose first coordinates are `χ`. -/
noncomputable def build (hQ : T.IsSection χ Q) (hχ : ∀ l, T.IsCharacter (χ l))
    (hK : ∀ (R : Type u) [CommRing R] [Algebra κ R],
      K.points R = {g ∈ T.points R | ∀ l, aeval (entries g) (χ l) = 0}) :
    UnipotentTower κ m (s + e) where
  S := buildS Q K
  ξ := buildξ χ Q K
  isLowerUnitriangular := by
    have h := isLowerUnitriangular_of_mem_points
      (buildS_mem hQ hK (X : Fin (s + e) → MvPolynomial (Fin (s + e)) κ))
    rwa [map_aeval_X] at h
  map_zero := by
    rw [buildS_map_aeval, show (fun l => (0 : Fin (s + e) → κ) (Fin.castAdd e l)) = 0 from rfl,
      show (fun j => (0 : Fin (s + e) → κ) (Fin.natAdd s j)) = 0 from rfl, hQ.map_zero,
      K.map_zero, one_mul]
  aeval_ξ i := by
    have h := aeval_buildξ hQ hχ hK (X : Fin (s + e) → MvPolynomial (Fin (s + e)) κ) i
    rwa [map_aeval_X] at h
  mul R _ _ x y := by
    have hxT := buildS_mem hQ hK x
    have hyT := buildS_mem hQ hK y
    have hxyT := mul_mem_points hxT hyT
    refine ⟨fun i => aeval (entries ((buildS Q K).map (aeval x) * (buildS Q K).map (aeval y)))
      (buildξ χ Q K i), (buildS_map_aeval_buildξ hQ hχ hK hxyT).symm, fun i hi => ?_⟩
    beta_reduce
    induction i using Fin.addCases with
    | left l₀ =>
      have hz : ∀ l, aeval (entries ((buildS Q K).map (aeval x) * (buildS Q K).map (aeval y)))
          (buildξ χ Q K (Fin.castAdd e l)) = x (Fin.castAdd e l) + y (Fin.castAdd e l) := by
        intro l
        rw [buildξ, Fin.append_left, hχ l R _ hxT _ hyT, values_buildS hQ hχ hK,
          values_buildS hQ hχ hK]
      refine ⟨fun l hl => ?_, hz l₀⟩
      induction l using Fin.addCases with
      | left l => rw [hz, (hi _ hl).1, (hi _ hl).2, add_zero]
      | right j =>
        rw [Fin.lt_def] at hl
        simp only [Fin.val_natAdd, Fin.val_castAdd] at hl
        omega
    | right j₀ =>
      have hcast : ∀ l : Fin s, Fin.castAdd e l < Fin.natAdd s j₀ := fun l => by
        rw [Fin.lt_def]
        simp only [Fin.val_natAdd, Fin.val_castAdd]
        omega
      have hxK := buildS_map_aeval_of_eq_zero hQ (K := K) (x := x) fun l => (hi _ (hcast l)).1
      have hyK := buildS_map_aeval_of_eq_zero hQ (K := K) (x := y) fun l => (hi _ (hcast l)).2
      obtain ⟨z, hz, hzi⟩ := K.mul R (fun j => x (Fin.natAdd s j)) (fun j => y (Fin.natAdd s j))
      have hzz : ∀ i, aeval (entries ((buildS Q K).map (aeval x) * (buildS Q K).map (aeval y)))
          (buildξ χ Q K i) = Fin.append (0 : Fin s → R) z i := fun i => by
        rw [hxK, hyK, hz, ← buildS_map_aeval_append_zero hQ z, aeval_buildξ hQ hχ hK]
      have h := hzi j₀ fun j hj => hi _ (natAdd_lt_natAdd hj)
      refine ⟨fun l hl => ?_, ?_⟩
      · rw [hzz]
        induction l using Fin.addCases with
        | left l => rw [Fin.append_left]; rfl
        | right j => rw [Fin.append_right]; exact h.1 j (lt_of_natAdd_lt_natAdd hl)
      · rw [hzz, Fin.append_right, h.2]
  inv R _ _ x := by
    have hxT := buildS_mem hQ hK x
    have hu := isLowerUnitriangular_of_mem_points hxT
    refine ⟨fun i => aeval (entries ((buildS Q K).map (aeval x))⁻¹) (buildξ χ Q K i), ?_,
      fun i hi l hl => ?_⟩
    · rw [buildS_map_aeval_buildξ hQ hχ hK (inv_mem_points T hxT), hu.mul_inv]
    beta_reduce
    induction i using Fin.addCases with
    | left l₀ =>
      induction l using Fin.addCases with
      | left l =>
        rw [buildξ, Fin.append_left, (hχ l).aeval_inv hxT, values_buildS hQ hχ hK, hi _ hl,
          neg_zero]
      | right j =>
        rw [Fin.lt_def] at hl
        simp only [Fin.val_natAdd, Fin.val_castAdd] at hl
        omega
    | right j₀ =>
      have hcast : ∀ l : Fin s, Fin.castAdd e l < Fin.natAdd s j₀ := fun l => by
        rw [Fin.lt_def]
        simp only [Fin.val_natAdd, Fin.val_castAdd]
        omega
      obtain ⟨w', hw', hw'i⟩ := K.inv R fun j => x (Fin.natAdd s j)
      have hinv : ((buildS Q K).map (aeval x))⁻¹ = K.S.map (aeval w') := by
        rw [buildS_map_aeval_of_eq_zero hQ fun l => hi _ (hcast l)]
        exact Matrix.inv_eq_right_inv hw'
      have hzz : ∀ i, aeval (entries ((buildS Q K).map (aeval x))⁻¹) (buildξ χ Q K i) =
          Fin.append (0 : Fin s → R) w' i := fun i => by
        rw [hinv, ← buildS_map_aeval_append_zero hQ w', aeval_buildξ hQ hχ hK]
      rw [hzz]
      induction l using Fin.addCases with
      | left l => rw [Fin.append_left]; rfl
      | right j =>
        rw [Fin.append_right]
        exact hw'i j₀ (fun j hj => hi _ (natAdd_lt_natAdd hj)) j (lt_of_natAdd_lt_natAdd hl)

/-- The tower built from a section has the points of `T`. -/
theorem build_points (hQ : T.IsSection χ Q) (hχ : ∀ l, T.IsCharacter (χ l))
    (hK : ∀ (R : Type u) [CommRing R] [Algebra κ R],
      K.points R = {g ∈ T.points R | ∀ l, aeval (entries g) (χ l) = 0})
    (R : Type u) [CommRing R] [Algebra κ R] : (build hQ hχ hK).points R = T.points R := by
  ext g
  exact ⟨fun ⟨x, hx⟩ => hx ▸ buildS_mem hQ hK x,
    fun hg => ⟨_, buildS_map_aeval_buildξ hQ hχ hK hg⟩⟩

/-- The first coordinates of the tower built from a section are the characters `χ`. -/
theorem build_ξ_castAdd (hQ : T.IsSection χ Q) (hχ : ∀ l, T.IsCharacter (χ l))
    (hK : ∀ (R : Type u) [CommRing R] [Algebra κ R],
      K.points R = {g ∈ T.points R | ∀ l, aeval (entries g) (χ l) = 0}) (l : Fin s) :
    (build hQ hχ hK).ξ (Fin.castAdd e l) = χ l :=
  Fin.append_left _ _ _

end Build

end UnipotentTower

end Tower

end Wound

end Singularity
