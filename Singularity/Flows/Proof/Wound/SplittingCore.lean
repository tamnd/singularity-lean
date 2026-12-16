/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Wound.Sections

/-!
# Wound transporters: splitting characters, the first coordinate and the normal form

This file is part of item F32b-C of the plan for the proof of Statement F (issue #1434). It proves the first steps of the input `Singularity.Wound.CharacterSplitting`.

* The normal form step (`Singularity.Wound.UnipotentTower.isCharacterSplitting_of_section`). Let `χ` be characters of a tower `T` with a section `Q`, let `K` be a tower whose points are the points of `T` where `χ` vanishes, and let the character `c` be an additive polynomial in `χ` with `c (S) ≠ 0`. Then `c` splits. The proof applies `Singularity.Wound.additiveNormalForm` to the additive polynomial: after an invertible additive change `ψ` of the characters, `c` is an additive polynomial with anisotropic principal part in the first `r > 0` new characters. The new characters have the section `Q ∘ ψ'` and the same zero set `K`, and `Singularity.Wound.UnipotentTower.build` gives the tower.
* The first coordinate `ξ 0` of a tower of length `1 + k` is a character, since coordinate `0` of a product is the sum. The matrix `S (a, 0)` is a section of it (`Singularity.Wound.UnipotentTower.firstSection`), and its zero set is the subtower. The subtower is normal, and every point `g` is `S (ξ 0 g, 0) * h` with `h` in the subtower.
* If a character `c` vanishes on the subtower, `c (g)` is the value of the polynomial `b (a) = c (S (a, 0))` at `ξ 0 g`. This polynomial is additive, hence a sum `∑ i, a i * X ^ p ^ i`, and the normal form step splits `c` (`Singularity.Wound.UnipotentTower.isCharacterSplitting_of_aeval_subtower_eq_zero`).
* A character of a tower of length `0` vanishes at the generic point, which is `1`.

## Main results

* `Singularity.Wound.UnipotentTower.isCharacterSplitting_of_section`: the normal form step.
* `Singularity.Wound.UnipotentTower.isCharacterSplitting_of_aeval_subtower_eq_zero`: characters vanishing on the subtower split.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

open MvPolynomial

namespace Singularity

namespace Wound

namespace UnipotentTower

section Substitution

variable {κ : Type u} [Field κ] {m : ℕ}

/-- Applying an algebra map to the values of a matrix of polynomials is substituting the images. -/
theorem map_map_aeval {σ A B : Type*} [CommRing A] [CommRing B] [Algebra κ A] [Algebra κ B]
    (φ : A →ₐ[κ] B) (M : Matrix (Fin m) (Fin m) (MvPolynomial σ κ)) (y : σ → A) :
    (M.map (aeval y)).map φ = M.map (aeval fun i => φ (y i)) := by
  rw [Matrix.map_map]
  congr 1
  funext q
  exact comp_aeval_apply y φ q

/-- Substituting `ψ'` and then `y` in `ψ i` gives `y i` when `ψ` composed with `ψ'` is the
identity. -/
theorem aeval_aeval_eq_self {a b : ℕ} {R : Type*} [CommRing R] [Algebra κ R]
    {ψ : Fin a → MvPolynomial (Fin b) κ} {ψ' : Fin b → MvPolynomial (Fin a) κ}
    (h : ∀ i, aeval ψ' (ψ i) = X i) (y : Fin a → R) (i : Fin a) :
    aeval (fun j => aeval y (ψ' j)) (ψ i) = y i := by
  have h' := comp_aeval_apply ψ' (aeval y) (ψ i)
  rw [h, aeval_X] at h'
  exact h'.symm

/-- A character of a tower of length `0` vanishes at the generic point. -/
theorem aeval_entries_S_eq_zero_of_isCharacter {T : UnipotentTower κ m 0}
    {c : MvPolynomial (Fin m × Fin m) κ} (hc : T.IsCharacter c) : aeval (entries T.S) c = 0 := by
  have h : T.S = 1 := by
    have h1 := map_aeval_zero_eq_one T.map_zero (MvPolynomial (Fin 0) κ)
    rwa [show (0 : Fin 0 → MvPolynomial (Fin 0) κ) = X from Subsingleton.elim _ _,
      map_aeval_X] at h1
  rw [h]
  exact hc.aeval_one_eq_zero

end Substitution

section NormalForm

variable {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] {m n : ℕ}

/-- **The normal form step.** If the character `c` is an additive polynomial in characters `χ`
with a section `Q` and a kernel tower `K`, and `c (S) ≠ 0`, then `c` splits. -/
theorem isCharacterSplitting_of_section {T : UnipotentTower κ m n} {s e : ℕ}
    {χ : Fin s → MvPolynomial (Fin m × Fin m) κ}
    {Q : Matrix (Fin m) (Fin m) (MvPolynomial (Fin s) κ)} {K : UnipotentTower κ m e}
    (hQ : T.IsSection χ Q) (hχ : ∀ l, T.IsCharacter (χ l))
    (hK : ∀ (R : Type u) [CommRing R] [Algebra κ R],
      K.points R = {g ∈ T.points R | ∀ l, aeval (entries g) (χ l) = 0})
    (hse : s + e = n) (d : Fin s → ℕ) (α : Fin s → ℕ → κ) {c : MvPolynomial (Fin m × Fin m) κ}
    (hc : ∀ (R : Type u) [CommRing R] [Algebra κ R], ∀ g ∈ T.points R,
      aeval (entries g) c = additivePolyEval p d α fun l => aeval (entries g) (χ l))
    (hc0 : aeval (entries T.S) c ≠ 0) : IsCharacterSplitting p T c := by
  have hα : ∃ l, ∃ i ≤ d l, α l i ≠ 0 := by
    by_contra h
    push Not at h
    refine hc0 ?_
    rw [hc _ T.S ⟨X, map_aeval_X _⟩, additivePolyEval]
    exact Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun i hi => by
      rw [h l i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)), _root_.map_zero, zero_mul]
  obtain ⟨r, e', ψ, ψ', d', α', hr, hre, hani, hψ, hψ', hadd⟩ := additiveNormalForm κ s d α hα
  subst hre
  have hψ0 : ∀ (R : Type u) [CommRing R] [Algebra κ R] (i : Fin (r + e')),
      aeval (0 : Fin (r + e') → R) (ψ i) = 0 := by
    intro R _ _ i
    have h := (hadd R 0 0).1 i
    rw [add_zero] at h
    exact left_eq_add.mp h
  have hψ'0 : ∀ (R : Type u) [CommRing R] [Algebra κ R] (j : Fin (r + e')),
      aeval (0 : Fin (r + e') → R) (ψ' j) = 0 := by
    intro R _ _ j
    have h := aeval_aeval_eq_self hψ' (0 : Fin (r + e') → R) j
    rwa [show (fun i => aeval (0 : Fin (r + e') → R) (ψ i)) = 0 from funext (hψ0 R)] at h
  set χ' : Fin (r + e') → MvPolynomial (Fin m × Fin m) κ := fun i => aeval χ (ψ i) with hχ'def
  have hval : ∀ {R : Type u} [CommRing R] [Algebra κ R] (g : Matrix (Fin m) (Fin m) R)
      (i : Fin (r + e')), aeval (entries g) (χ' i) = aeval (fun l => aeval (entries g) (χ l)) (ψ i) :=
    fun g i => comp_aeval_apply χ (aeval (entries g)) (ψ i)
  have hχ' : ∀ i, T.IsCharacter (χ' i) := by
    intro i R _ _ g hg h hh
    rw [hval, hval, hval, ← (hadd R (fun l => aeval (entries g) (χ l))
      (fun l => aeval (entries h) (χ l))).1 i]
    exact congrArg (fun y : Fin (r + e') → R => aeval y (ψ i)) (funext fun l => hχ l R g hg h hh)
  have hQ' : T.IsSection χ' (Q.map (aeval ψ')) := by
    refine ⟨fun R _ _ y => ?_, fun R _ _ y i => ?_, ?_⟩
    · rw [map_aeval_map_aeval]
      exact hQ.mem R _
    · rw [map_aeval_map_aeval, hval, show (fun l => aeval (entries (Q.map (aeval fun j =>
        aeval y (ψ' j)))) (χ l)) = fun j => aeval y (ψ' j) from funext (hQ.aeval_χ R _)]
      exact aeval_aeval_eq_self hψ y i
    · rw [map_aeval_map_aeval,
        show (fun j => aeval (0 : Fin (r + e') → κ) (ψ' j)) = 0 from funext (hψ'0 κ)]
      exact hQ.map_zero
  have hK' : ∀ (R : Type u) [CommRing R] [Algebra κ R],
      K.points R = {g ∈ T.points R | ∀ i, aeval (entries g) (χ' i) = 0} := by
    intro R _ _
    rw [hK R]
    ext g
    simp only [Set.mem_ofPred_eq]
    refine and_congr_right fun _ => ⟨fun h i => ?_, fun h j => ?_⟩
    · rw [hval, show (fun l => aeval (entries g) (χ l)) = 0 from funext h]
      exact hψ0 R i
    · have h' := aeval_aeval_eq_self hψ' (fun l => aeval (entries g) (χ l)) j
      rw [show (fun i => aeval (fun l => aeval (entries g) (χ l)) (ψ i)) = 0 from
        funext fun i => (hval g i).symm.trans (h i), hψ'0 R] at h'
      exact h'.symm
  have hξ : ∀ l, ((build hQ' hχ' hK').cast (Nat.add_assoc r e' e)).ξ (Fin.castAdd (e' + e) l) =
      χ' (Fin.castAdd e' l) := fun l => by
    rw [cast_ξ, show Fin.cast (Nat.add_assoc r e' e).symm (Fin.castAdd (e' + e) l) =
      Fin.castAdd e (Fin.castAdd e' l) from Fin.ext rfl, build_ξ_castAdd]
  refine ⟨r, e' + e, (build hQ' hχ' hK').cast (Nat.add_assoc r e' e), d', α', hr, by omega, hani,
    fun l => ?_, fun R _ _ => ⟨?_, fun g hg => ?_⟩⟩
  · rw [hξ]
    exact hχ' _
  · rw [cast_points, build_points]
  · rw [hc R g hg, (hadd R (fun l => aeval (entries g) (χ l)) 0).2]
    congr 1
    funext l
    rw [hξ, hval]

end NormalForm

section First

variable {κ : Type u} [Field κ] {m k : ℕ} (T : UnipotentTower κ m (1 + k))

/-- The first coordinate of a tower is a character. -/
theorem isCharacter_ξ_castAdd_one (l : Fin 1) : T.IsCharacter (T.ξ (Fin.castAdd k l)) := by
  intro R _ _ g hg h hh
  obtain ⟨x, rfl⟩ := hg
  obtain ⟨y, rfl⟩ := hh
  obtain ⟨z, hz, hzi⟩ := T.mul R x y
  have h0 : ∀ j < Fin.castAdd k l, x j = 0 ∧ y j = 0 := fun j hj => by
    have hl := l.isLt
    rw [Fin.lt_def, Fin.val_castAdd] at hj
    omega
  rw [hz, aeval_entries_ξ, aeval_entries_ξ, aeval_entries_ξ]
  exact (hzi _ h0).2

/-- The section `a ↦ S (a, 0)` of the first coordinate. -/
noncomputable def firstSection : Matrix (Fin m) (Fin m) (MvPolynomial (Fin 1) κ) :=
  T.S.map (aeval (Fin.append (X : Fin 1 → MvPolynomial (Fin 1) κ) 0))

theorem firstSection_map_aeval {R : Type u} [CommRing R] [Algebra κ R] (y : Fin 1 → R) :
    T.firstSection.map (aeval y) = T.S.map (aeval (Fin.append y 0)) := by
  rw [firstSection, map_aeval_map_aeval,
    show (fun i => aeval y (Fin.append (X : Fin 1 → MvPolynomial (Fin 1) κ) 0 i)) =
      Fin.append y 0 from funext fun i => Fin.addCases (fun l => by simp) (fun j => by simp) i]

/-- The matrix `S (a, 0)` is a section of the first coordinate. -/
theorem isSection_firstSection :
    T.IsSection (fun l : Fin 1 => T.ξ (Fin.castAdd k l)) T.firstSection where
  mem R _ _ y := ⟨_, (T.firstSection_map_aeval y).symm⟩
  aeval_χ R _ _ y l := by rw [firstSection_map_aeval, aeval_entries_ξ, Fin.append_left]
  map_zero := by
    rw [firstSection_map_aeval, show Fin.append (0 : Fin 1 → κ) (0 : Fin k → κ) = 0 from
      funext fun i => Fin.addCases (fun l => by simp) (fun j => by simp) i]
    exact T.map_zero

variable {R : Type u} [CommRing R] [Algebra κ R]

/-- The point `S (a, 0)`. -/
noncomputable def firstPoint (a : R) : Matrix (Fin m) (Fin m) R :=
  T.firstSection.map (aeval fun _ => a)

theorem firstPoint_mem (a : R) : T.firstPoint a ∈ T.points R :=
  T.isSection_firstSection.mem R _

theorem aeval_firstPoint (a : R) : aeval (entries (T.firstPoint a)) (T.ξ (Fin.castAdd k 0)) = a :=
  T.isSection_firstSection.aeval_χ R _ 0

theorem firstPoint_zero : T.firstPoint (0 : R) = 1 :=
  map_aeval_zero_eq_one T.isSection_firstSection.map_zero R

theorem firstPoint_map {A B : Type u} [CommRing A] [CommRing B] [Algebra κ A] [Algebra κ B]
    (φ : A →ₐ[κ] B) (a : A) : (T.firstPoint a).map φ = T.firstPoint (φ a) :=
  map_map_aeval φ _ _

/-- The points of the subtower are the points where the first coordinate vanishes. -/
theorem mem_subtower_points {g : Matrix (Fin m) (Fin m) R} :
    g ∈ T.subtower.points R ↔ g ∈ T.points R ∧ aeval (entries g) (T.ξ (Fin.castAdd k 0)) = 0 := by
  rw [subtower_points]
  simp only [Set.mem_ofPred_eq]
  exact and_congr_right fun _ => Fin.forall_fin_one

/-- The point `S (ξ 0 g, 0)⁻¹ * g` lies in the subtower. -/
theorem firstPoint_inv_mul_mem {g : Matrix (Fin m) (Fin m) R} (hg : g ∈ T.points R) :
    (T.firstPoint (aeval (entries g) (T.ξ (Fin.castAdd k 0))))⁻¹ * g ∈ T.subtower.points R := by
  have hs := T.firstPoint_mem (aeval (entries g) (T.ξ (Fin.castAdd k 0)))
  have hχ := T.isCharacter_ξ_castAdd_one 0
  rw [mem_subtower_points]
  refine ⟨mul_mem_points (inv_mem_points T hs) hg, ?_⟩
  rw [hχ R _ (inv_mem_points T hs) _ hg, hχ.aeval_inv hs, aeval_firstPoint, neg_add_cancel]

theorem firstPoint_mul_inv_mul (a : R) (g : Matrix (Fin m) (Fin m) R) :
    T.firstPoint a * ((T.firstPoint a)⁻¹ * g) = g := by
  rw [← mul_assoc, (isLowerUnitriangular_of_mem_points (T.firstPoint_mem a)).mul_inv, one_mul]

/-- The subtower is normal. -/
theorem mul_mul_inv_mem_subtower {g h : Matrix (Fin m) (Fin m) R} (hg : g ∈ T.points R)
    (hh : h ∈ T.subtower.points R) : g * h * g⁻¹ ∈ T.subtower.points R := by
  rw [mem_subtower_points] at hh ⊢
  have hχ := T.isCharacter_ξ_castAdd_one 0
  have hgh := mul_mem_points hg hh.1
  refine ⟨mul_mem_points hgh (inv_mem_points T hg), ?_⟩
  rw [hχ R _ hgh _ (inv_mem_points T hg), hχ R _ hg _ hh.1, hχ.aeval_inv hg, hh.2, add_zero,
    add_neg_cancel]

end First

section CaseOne

variable {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] {m k : ℕ}
  (T : UnipotentTower κ m (1 + k))

/-- The polynomial `b (a) = c (S (a, 0))` in one variable. -/
noncomputable def firstValue (c : MvPolynomial (Fin m × Fin m) κ) : Polynomial κ :=
  aeval (entries (T.firstPoint (Polynomial.X : Polynomial κ))) c

theorem aeval_firstValue {R : Type u} [CommRing R] [Algebra κ R]
    (c : MvPolynomial (Fin m × Fin m) κ) (a : R) :
    Polynomial.aeval a (T.firstValue c) = aeval (entries (T.firstPoint a)) c := by
  rw [firstValue, aeval_entries_map, firstPoint_map, Polynomial.aeval_X]

/-- **Characters vanishing on the subtower split.** -/
theorem isCharacterSplitting_of_aeval_subtower_eq_zero {c : MvPolynomial (Fin m × Fin m) κ}
    (hc : T.IsCharacter c) (hc1 : aeval (entries T.subtower.S) c = 0)
    (hc0 : aeval (entries T.S) c ≠ 0) : IsCharacterSplitting p T c := by
  have hχ := T.isCharacter_ξ_castAdd_one 0
  have hvan : ∀ (R : Type u) [CommRing R] [Algebra κ R], ∀ h ∈ T.subtower.points R,
      aeval (entries h) c = 0 := by
    intro R _ _ h hh
    obtain ⟨y, rfl⟩ := hh
    have h' : aeval (entries (T.subtower.S.map (aeval y))) c = 0 := by
      rw [← aeval_entries_map, hc1, _root_.map_zero]
    exact h'
  have hval : ∀ (R : Type u) [CommRing R] [Algebra κ R], ∀ g ∈ T.points R,
      aeval (entries g) c =
        Polynomial.aeval (aeval (entries g) (T.ξ (Fin.castAdd k 0))) (T.firstValue c) := by
    intro R _ _ g hg
    have hh := T.firstPoint_inv_mul_mem hg
    conv_lhs => rw [← T.firstPoint_mul_inv_mul (aeval (entries g) (T.ξ (Fin.castAdd k 0))) g]
    rw [hc R _ (T.firstPoint_mem _) _ (T.mem_subtower_points.1 hh).1, hvan R _ hh, add_zero,
      aeval_firstValue]
  have hadd : ∀ (R : Type u) [CommRing R] [Algebra κ R] (a a' : R),
      Polynomial.aeval (a + a') (T.firstValue c) =
        Polynomial.aeval a (T.firstValue c) + Polynomial.aeval a' (T.firstValue c) := by
    intro R _ _ a a'
    have h1 := T.firstPoint_mem a
    have h2 := T.firstPoint_mem a'
    have h := hval R _ (mul_mem_points h1 h2)
    rw [hc R _ h1 _ h2, hχ R _ h1 _ h2, T.aeval_firstPoint, T.aeval_firstPoint,
      ← T.aeval_firstValue, ← T.aeval_firstValue] at h
    exact h.symm
  obtain ⟨D, a, hD⟩ := exists_eq_sum_X_pow_of_additive (p := p) (T.firstValue c) (hadd _ _ _)
  refine isCharacterSplitting_of_section T.isSection_firstSection T.isCharacter_ξ_castAdd_one
    T.subtower_points rfl (fun _ => D) (fun _ => a) (fun R _ _ g hg => ?_) hc0
  rw [hval R g hg, hD]
  simp only [additivePolyEval, Fin.sum_univ_one, map_sum, map_mul, Polynomial.aeval_C, map_pow,
    Polynomial.aeval_X]

end CaseOne

end UnipotentTower

end Wound

end Singularity
