/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.Additive.Composition
import Singularity.Charts.Letter.Additive.VectorConnected

/-!
# Characters as additive maps

Statement C, issue #1435 (R1 block B3.3). A character `characterEval p χ` with coefficients in a
set `B` commutes with the automorphisms fixing `B`. The characters vanishing on a set of vectors
form a subspace of the coefficient lists, and over an infinite field a character that vanishes
everywhere is zero. A matrix of p-polynomials gives a homomorphism of vector groups; it commutes
with the automorphisms fixing its coefficients, so over an algebraically closed field of infinite
rank its range is connected. Finally, in characteristic `p` over an infinite field, a polynomial
in one or several variables that is additive as a function is a p-polynomial or a character.

* `CoeffsMem.apply_additivePolyEval` and `map_characterEval_of_coeffsMem`: evaluation commutes
  with the automorphisms fixing the coefficients.
* `charAnnihilator`, `eq_zero_of_forall_characterEval_eq_zero` and `charAnnihilator_univ`: the
  characters vanishing on a set.
* `additivePolyMatrixHom`, `characterEval_additivePolyMatrixAddHom`,
  `additivePolyMatrixHom_smul` and `isConnectedSubgroup_range_additivePolyMatrixHom`: the
  homomorphism of a matrix of p-polynomials.
* `exists_additivePolyEval_of_eval_add` and `exists_characterEval_of_eval_add`: additive
  polynomials.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

namespace Singularity.Charts.Letter

open Set Polynomial Dimension

universe u v w w'

section Fixed

variable (p : ℕ) {κ : Type v} [Field κ]

/-- A ring endomorphism fixing every coefficient of `a` commutes with evaluation at `a`. -/
theorem map_additivePolyEval_of_forall_coeff (f : κ →+* κ) {a : κ[X]}
    (ha : ∀ n, f (a.coeff n) = a.coeff n) (x : κ) :
    f (additivePolyEval p a x) = additivePolyEval p a (f x) := by
  have h : a.map f = a := Polynomial.ext fun n => by rw [coeff_map, ha]
  rw [← additivePolyEval_map, h]

/-- The coefficients of a polynomial form a finite set. -/
theorem finite_range_coeff (a : κ[X]) : (range a.coeff).Finite := by
  refine ((a.coeffs.finite_toSet).insert 0).subset ?_
  rintro _ ⟨n, rfl⟩
  by_cases h : a.coeff n = 0
  · exact Or.inl h
  · exact Or.inr (coeff_mem_coeffs h)

variable {L : Type u} [Field L] [Algebra L κ]

/-- An automorphism fixing a set `B` that holds the coefficients of `a` commutes with evaluation
at `a`. -/
theorem CoeffsMem.apply_additivePolyEval {B : Set κ} {a : κ[X]} (ha : CoeffsMem B a)
    {σ : κ ≃ₐ[L] κ} (hσ : σ ∈ fixingSubgroup (κ ≃ₐ[L] κ) B) (x : κ) :
    σ (additivePolyEval p a x) = additivePolyEval p a (σ x) :=
  map_additivePolyEval_of_forall_coeff p (σ : κ →+* κ)
    (fun n => (mem_fixingSubgroup_iff (κ ≃ₐ[L] κ)).1 hσ _ (ha n)) x

/-- An automorphism fixing a set `B` that holds the coefficients of `χ` commutes with the
character `χ`. -/
theorem map_characterEval_of_coeffsMem {ι : Type w} [Fintype ι] {B : Set κ} {χ : ι → κ[X]}
    (hχ : ∀ i, CoeffsMem B (χ i)) {σ : κ ≃ₐ[L] κ} (hσ : σ ∈ fixingSubgroup (κ ≃ₐ[L] κ) B)
    (z : ι → κ) : σ (characterEval p χ z) = characterEval p χ fun i => σ (z i) := by
  rw [characterEval, map_sum]
  exact Finset.sum_congr rfl fun i _ => (hχ i).apply_additivePolyEval p hσ (z i)

end Fixed

section Annihilator

variable (p : ℕ) {κ : Type v} [Field κ] {ι : Type w} [Fintype ι]

/-- The characters vanishing on a set `C` of vectors, a subspace of the coefficient lists. -/
def charAnnihilator (C : Set (ι → κ)) : Submodule κ (ι → κ[X]) where
  carrier := {χ | ∀ z ∈ C, characterEval p χ z = 0}
  add_mem' hχ hψ z hz := by rw [characterEval_add_left, hχ z hz, hψ z hz, add_zero]
  zero_mem' z _ := characterEval_zero_left p z
  smul_mem' c _ hχ z hz := by rw [characterEval_smul_left, hχ z hz, mul_zero]

@[simp] theorem mem_charAnnihilator {C : Set (ι → κ)} {χ : ι → κ[X]} :
    χ ∈ charAnnihilator p C ↔ ∀ z ∈ C, characterEval p χ z = 0 :=
  Iff.rfl

theorem charAnnihilator_anti {C D : Set (ι → κ)} (h : C ⊆ D) :
    charAnnihilator p D ≤ charAnnihilator p C :=
  fun _ hχ z hz => hχ z (h hz)

variable [Fact p.Prime] [Infinite κ]

/-- Over an infinite field, a character that vanishes at every vector is zero. -/
theorem eq_zero_of_forall_characterEval_eq_zero {χ : ι → κ[X]}
    (h : ∀ z, characterEval p χ z = 0) : χ = 0 := by
  classical
  funext i
  exact eq_zero_of_forall_additivePolyEval_eq_zero p fun t => by
    rw [← characterEval_single_right p χ i t, h]

/-- Over an infinite field, a character is determined by its values. -/
theorem characterEval_ext {χ ψ : ι → κ[X]} (h : ∀ z, characterEval p χ z = characterEval p ψ z) :
    χ = ψ := by
  classical
  funext i
  exact additivePolyEval_ext p fun t => by
    rw [← characterEval_single_right p χ i t, ← characterEval_single_right p ψ i t, h]

theorem charAnnihilator_univ : charAnnihilator p (univ : Set (ι → κ)) = ⊥ :=
  eq_bot_iff.2 fun _ hχ => (Submodule.mem_bot κ).2
    (eq_zero_of_forall_characterEval_eq_zero p fun z => hχ z (mem_univ z))

end Annihilator

section Matrix

variable (p : ℕ) {κ : Type v} [Field κ] [Fact p.Prime] [CharP κ p] {ι : Type w} [Fintype ι]
  {ι' : Type w'}

/-- The additive map of a matrix `Φ` of p-polynomials: coordinate `j` of the image of `z` is the
character `Φ j` at `z`. -/
noncomputable def additivePolyMatrixAddHom (Φ : ι' → ι → κ[X]) : (ι → κ) →+ (ι' → κ) :=
  AddMonoidHom.pi fun j => characterAddHom p (Φ j)

@[simp] theorem additivePolyMatrixAddHom_apply (Φ : ι' → ι → κ[X]) (z : ι → κ) (j : ι') :
    additivePolyMatrixAddHom p Φ z j = characterEval p (Φ j) z :=
  rfl

/-- The homomorphism of vector groups of a matrix `Φ` of p-polynomials. -/
noncomputable def additivePolyMatrixHom (Φ : ι' → ι → κ[X]) :
    Multiplicative (ι → κ) →* Multiplicative (ι' → κ) :=
  AddMonoidHom.toMultiplicative (additivePolyMatrixAddHom p Φ)

@[simp] theorem toAdd_additivePolyMatrixHom (Φ : ι' → ι → κ[X]) (z : Multiplicative (ι → κ))
    (j : ι') :
    Multiplicative.toAdd (additivePolyMatrixHom p Φ z) j =
      characterEval p (Φ j) (Multiplicative.toAdd z) :=
  rfl

/-- A character after a matrix is the character with coordinates the sums over `j` of the
composites of `χ j` with `Φ j i`. -/
theorem characterEval_additivePolyMatrixAddHom [Fintype ι'] (χ : ι' → κ[X])
    (Φ : ι' → ι → κ[X]) (z : ι → κ) :
    characterEval p χ (additivePolyMatrixAddHom p Φ z) =
      characterEval p (fun i => ∑ j, additiveComp p (χ j) (Φ j i)) z := by
  simp only [characterEval, additivePolyMatrixAddHom_apply, additivePolyEval_sum_right,
    additivePolyEval_sum_left, additivePolyEval_additiveComp]
  exact Finset.sum_comm

variable {L : Type u} [Field L] [Algebra L κ]

/-- The homomorphism of a matrix commutes with the automorphisms fixing a set that holds its
coefficients. -/
theorem additivePolyMatrixHom_smul {B : Set κ} {Φ : ι' → ι → κ[X]}
    (hΦ : ∀ j i, CoeffsMem B (Φ j i)) {σ : κ ≃ₐ[L] κ} (hσ : σ ∈ fixingSubgroup (κ ≃ₐ[L] κ) B)
    (z : Multiplicative (ι → κ)) :
    additivePolyMatrixHom p Φ (σ • z) = σ • additivePolyMatrixHom p Φ z :=
  multiplicativePi_ext fun j => by
    rw [toAdd_additivePolyMatrixHom, toAdd_algEquiv_smul, toAdd_additivePolyMatrixHom,
      map_characterEval_of_coeffsMem p (hΦ j) hσ]
    rfl

/-- Over an algebraically closed field of infinite rank, the range of the homomorphism of a matrix
of p-polynomials is connected. -/
theorem isConnectedSubgroup_range_additivePolyMatrixHom [IsAlgClosed κ] [Finite ι']
    (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ) (Φ : ι' → ι → κ[X]) :
    IsConnectedSubgroup (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ)
      (additivePolyMatrixHom p Φ).range := by
  classical
  set B : Set κ := ⋃ j, ⋃ i, range (Φ j i).coeff
  have hB : B.Finite := finite_iUnion fun j => finite_iUnion fun i => finite_range_coeff (Φ j i)
  have hΦ : ∀ j i, CoeffsMem B (Φ j i) := fun j i n =>
    mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨i, mem_range_self n⟩⟩
  exact isConnectedSubgroup_range_pi hinf
    ((AlgebraicIndependent.matroid L κ).isRkFinite_of_finite hB) _
    fun σ hσ z => additivePolyMatrixHom_smul p hΦ hσ z

end Matrix

section Additive

variable (p : ℕ) {κ : Type v} [Field κ] [Fact p.Prime] [CharP κ p] [Infinite κ]

/-- Over an infinite field of characteristic `p`, a polynomial that is additive as a function is
the polynomial of a coefficient list. -/
theorem exists_additivePolyToPoly_eq_of_eval_add {Q : κ[X]}
    (h : ∀ x y, Q.eval (x + y) = Q.eval x + Q.eval y) : ∃ a : κ[X], additivePolyToPoly p a = Q :=
  (isPPolynomial_iff_exists_additivePolyToPoly p).1 (isPPolynomial_of_eval_add p h)

theorem exists_additivePolyEval_of_eval_add {Q : κ[X]}
    (h : ∀ x y, Q.eval (x + y) = Q.eval x + Q.eval y) :
    ∃ a : κ[X], ∀ x, Q.eval x = additivePolyEval p a x := by
  obtain ⟨a, rfl⟩ := exists_additivePolyToPoly_eq_of_eval_add p h
  exact ⟨a, eval_additivePolyToPoly p a⟩

/-- Over an infinite field of characteristic `p`, a polynomial in the coordinates that is additive
as a function of the vector is a character. -/
theorem exists_characterEval_of_eval_add {ι : Type w} [Fintype ι] {Q : MvPolynomial ι κ}
    (h : ∀ x y, MvPolynomial.eval (x + y) Q = MvPolynomial.eval x Q + MvPolynomial.eval y Q) :
    ∃ χ : ι → κ[X], ∀ z, MvPolynomial.eval z Q = characterEval p χ z := by
  classical
  let q : ι → κ[X] := fun i => MvPolynomial.aeval (Pi.single i X : ι → κ[X]) Q
  have hq : ∀ i t, (q i).eval t = MvPolynomial.eval (Pi.single i t) Q := by
    intro i t
    show Polynomial.eval t (MvPolynomial.aeval _ Q) = _
    rw [MvPolynomial.aeval_def, ← coe_evalRingHom, MvPolynomial.eval₂_comp_left]
    have h1 : (evalRingHom t).comp (algebraMap κ κ[X]) = RingHom.id κ := by ext; simp
    have h2 : (evalRingHom t ∘ (Pi.single i X : ι → κ[X])) = Pi.single i t := by
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [Pi.single_eq_of_ne hj]
    rw [h1, h2]
    rfl
  have hadd : ∀ i x y, (q i).eval (x + y) = (q i).eval x + (q i).eval y := fun i x y => by
    rw [hq, hq, hq, Pi.single_add, h]
  choose a ha using fun i => exists_additivePolyEval_of_eval_add p (hadd i)
  refine ⟨a, fun z => ?_⟩
  let F : (ι → κ) →+ κ := AddMonoidHom.mk' (fun z => MvPolynomial.eval z Q) h
  have hz : MvPolynomial.eval z Q = ∑ i, MvPolynomial.eval (Pi.single i (z i)) Q := by
    conv_lhs => rw [← Finset.univ_sum_single z]
    exact map_sum F _ _
  rw [characterEval, hz]
  exact Finset.sum_congr rfl fun i _ => by rw [← hq, ha]

end Additive

end Singularity.Charts.Letter
