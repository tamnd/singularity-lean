/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Wound.AnisotropicNorm
import Singularity.Flows.Proof.Wound.Cocycle
import Singularity.Flows.Proof.Wound.Kernel
import Singularity.Flows.Proof.Wound.MonicBasis
import Singularity.Flows.Proof.Wound.SplittingCore

/-!
# Wound transporters: character splitting

This file completes item F32b-C of the plan for the proof of Statement F (issue #1434). It proves the input `Singularity.Wound.CharacterSplitting`, and with it the bound on wound transporters `Singularity.Wound.UnitriangularNormLeOneOfWound`.

The proof is an induction on the length `1 + k` of the tower `T`. The case of a character `c` vanishing on the subtower `T'`, where the first coordinate `x₀` vanishes, is in `Proof/Wound/SplittingCore.lean`. Otherwise `c` is a character of `T'` that is nonzero at its generic point, and by induction `c = P (χ)` on `T'` for characters `χ` of `T'` and an additive polynomial `P` with anisotropic principal part.

* Conjugation by points of `T` keeps `χ` (`Singularity.Wound.UnipotentTower.aeval_inv_mul_mul_eq`): at the generic points `g` of `T` and `h` of `T'`, the polynomials `f = χ (g⁻¹ h g) - χ (h)` have no constant term and `P (f) = c (g⁻¹ h g) - c (h) = 0`, so `f = 0` since the kernel of `P` is constant (`Singularity.Wound.anisotropicKernelConstant`).
* The cocycle `w (a, a') = S (a + a', 0)⁻¹ * S (a, 0) * S (a', 0)` lies in `T'`, and `P (χ (w)) = c (w)` is the coboundary of `-b`, where `b (a) = c (S (a, 0))`. By `Singularity.Wound.cocycleIsCoboundary`, `χ (w) = E (a + a') - E (a) - E (a')` for polynomials `E` without constant term (`Singularity.Wound.UnipotentTower.exists_coboundary`).
* The polynomials `χ̃ (g) = χ (S (x₀ g, 0)⁻¹ * g) - E (x₀ g)` are characters of `T` (`Singularity.Wound.UnipotentTower.isCharacter_splitChar`), and `c = P (χ̃) + β (x₀)` for an additive polynomial `β` in one variable.
* The characters `(χ̃, x₀)` have the section `(y, a) ↦ S (a, 0) * T₁ (y + E (a), 0)`, where `T₁` is the tower of the induction, and their zero set is the subtower of `T₁`. The normal form step (`Singularity.Wound.UnipotentTower.isCharacterSplitting_of_section`) splits `c`.

## Main results

* `Singularity.Wound.characterSplitting`: the input `CharacterSplitting p` holds.
* `Singularity.Wound.unitriangularNormLeOneOfWound`: wound transporters are bounded.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

open MvPolynomial

namespace Singularity

namespace Wound

namespace UnipotentTower

section Conjugate

variable {κ : Type u} [Field κ] {m k : ℕ} (T : UnipotentTower κ m (1 + k))
  {R : Type u} [CommRing R] [Algebra κ R]

/-- The subtower is normal, in the form `g⁻¹ * h * g`. -/
theorem inv_mul_mul_mem_subtower {g h : Matrix (Fin m) (Fin m) R} (hg : g ∈ T.points R)
    (hh : h ∈ T.subtower.points R) : g⁻¹ * h * g ∈ T.subtower.points R := by
  rw [mem_subtower_points] at hh ⊢
  have hχ := T.isCharacter_ξ_castAdd_one 0
  have hgi := inv_mem_points T hg
  have hgh := mul_mem_points hgi hh.1
  refine ⟨mul_mem_points hgh hg, ?_⟩
  rw [hχ R _ hgh _ hg, hχ R _ hgi _ hh.1, hχ.aeval_inv hg, hh.2, add_zero, neg_add_cancel]

theorem firstPoint_isLowerUnitriangular (a : R) : IsLowerUnitriangular (T.firstPoint a) :=
  isLowerUnitriangular_of_mem_points (T.firstPoint_mem a)

/-- The cocycle `S (a + a', 0)⁻¹ * S (a, 0) * S (a', 0)` lies in the subtower. -/
theorem firstCocycle_mem (a a' : R) :
    (T.firstPoint (a + a'))⁻¹ * (T.firstPoint a * T.firstPoint a') ∈ T.subtower.points R := by
  have hχ := T.isCharacter_ξ_castAdd_one 0
  have h0 := T.firstPoint_mem (a + a')
  have h1 := inv_mem_points T h0
  have h2 := mul_mem_points (T.firstPoint_mem a) (T.firstPoint_mem a')
  rw [mem_subtower_points]
  refine ⟨mul_mem_points h1 h2, ?_⟩
  rw [hχ R _ h1 _ h2, hχ R _ (T.firstPoint_mem a) _ (T.firstPoint_mem a'), hχ.aeval_inv h0,
    aeval_firstPoint, aeval_firstPoint, aeval_firstPoint, neg_add_cancel]

theorem firstCocycle_map {A B : Type u} [CommRing A] [CommRing B] [Algebra κ A] [Algebra κ B]
    (φ : A →ₐ[κ] B) (a a' : A) :
    ((T.firstPoint (a + a'))⁻¹ * (T.firstPoint a * T.firstPoint a')).map φ =
      (T.firstPoint (φ a + φ a'))⁻¹ * (T.firstPoint (φ a) * T.firstPoint (φ a')) := by
  rw [Matrix.map_mul, Matrix.map_mul,
    ← map_inv_of_isLowerUnitriangular φ (T.firstPoint_isLowerUnitriangular _), firstPoint_map,
    firstPoint_map, firstPoint_map, map_add]

/-- The polynomial `q (S (x₀ g, 0)⁻¹ * g)` in the entries of `g`. -/
noncomputable def firstRest (q : MvPolynomial (Fin m × Fin m) κ) : MvPolynomial (Fin m × Fin m) κ :=
  aeval (entries ((T.firstSection.map (aeval fun _ : Fin 1 => T.ξ (Fin.castAdd k 0)))⁻¹ *
    varMatrix κ m)) q

theorem aeval_firstRest (q : MvPolynomial (Fin m × Fin m) κ) (g : Matrix (Fin m) (Fin m) R) :
    aeval (entries g) (T.firstRest q) =
      aeval (entries ((T.firstPoint (aeval (entries g) (T.ξ (Fin.castAdd k 0))))⁻¹ * g)) q := by
  have hu : IsLowerUnitriangular
      (T.firstSection.map (aeval fun _ : Fin 1 => T.ξ (Fin.castAdd k 0))) :=
    T.isSection_firstSection.isLowerUnitriangular.map (aeval _).toRingHom
  rw [firstRest, aeval_entries_map, Matrix.map_mul,
    ← map_inv_of_isLowerUnitriangular (aeval (entries g)) hu, map_aeval_map_aeval, varMatrix_map]
  rfl

variable {r : ℕ}

/-- The candidate characters `χ (S (x₀ g, 0)⁻¹ * g) - E (x₀ g)`. -/
noncomputable def splitChar (χ : Fin r → MvPolynomial (Fin m × Fin m) κ)
    (E : Fin r → Polynomial κ) (l : Fin r) : MvPolynomial (Fin m × Fin m) κ :=
  T.firstRest (χ l) - Polynomial.aeval (T.ξ (Fin.castAdd k 0)) (E l)

theorem aeval_splitChar (χ : Fin r → MvPolynomial (Fin m × Fin m) κ) (E : Fin r → Polynomial κ)
    (g : Matrix (Fin m) (Fin m) R) (l : Fin r) :
    aeval (entries g) (T.splitChar χ E l) =
      aeval (entries ((T.firstPoint (aeval (entries g) (T.ξ (Fin.castAdd k 0))))⁻¹ * g)) (χ l) -
        Polynomial.aeval (aeval (entries g) (T.ξ (Fin.castAdd k 0))) (E l) := by
  rw [splitChar, map_sub, aeval_firstRest,
    (Polynomial.aeval_algHom_apply (aeval (entries g)) _ _).symm]

/-- The characters `(χ̃, x₀)` of the splitting. -/
noncomputable def splitChars (χ : Fin r → MvPolynomial (Fin m × Fin m) κ)
    (E : Fin r → Polynomial κ) : Fin (r + 1) → MvPolynomial (Fin m × Fin m) κ :=
  Fin.snoc (α := fun _ => MvPolynomial (Fin m × Fin m) κ) (T.splitChar χ E)
    (T.ξ (Fin.castAdd k 0))

theorem splitChars_castSucc (χ : Fin r → MvPolynomial (Fin m × Fin m) κ)
    (E : Fin r → Polynomial κ) (l : Fin r) :
    T.splitChars χ E (Fin.castSucc l) = T.splitChar χ E l := by
  rw [splitChars, Fin.snoc_castSucc]

theorem splitChars_last (χ : Fin r → MvPolynomial (Fin m × Fin m) κ)
    (E : Fin r → Polynomial κ) : T.splitChars χ E (Fin.last r) = T.ξ (Fin.castAdd k 0) := by
  rw [splitChars, Fin.snoc_last]

variable {e : ℕ}

/-- The section `(y, a) ↦ S (a, 0) * T₁ (y + E (a), 0)` of the characters `(χ̃, x₀)`. -/
noncomputable def splitSection (T₁ : UnipotentTower κ m (r + e)) (E : Fin r → Polynomial κ) :
    Matrix (Fin m) (Fin m) (MvPolynomial (Fin (r + 1)) κ) :=
  T.firstSection.map (aeval fun _ : Fin 1 => (X (Fin.last r) : MvPolynomial (Fin (r + 1)) κ)) *
    T₁.S.map (aeval (Fin.append (fun l => X (Fin.castSucc l) +
      Polynomial.aeval (X (Fin.last r) : MvPolynomial (Fin (r + 1)) κ) (E l)) 0))

theorem splitSection_map_aeval (T₁ : UnipotentTower κ m (r + e)) (E : Fin r → Polynomial κ)
    (y : Fin (r + 1) → R) :
    (T.splitSection T₁ E).map (aeval y) = T.firstPoint (y (Fin.last r)) *
      T₁.S.map (aeval (Fin.append (fun l => y (Fin.castSucc l) +
        Polynomial.aeval (y (Fin.last r)) (E l)) 0)) := by
  have h2 : (fun i => aeval y (Fin.append (fun l => X (Fin.castSucc l) +
      Polynomial.aeval (X (Fin.last r) : MvPolynomial (Fin (r + 1)) κ) (E l))
        (0 : Fin e → MvPolynomial (Fin (r + 1)) κ) i)) =
      Fin.append (fun l => y (Fin.castSucc l) + Polynomial.aeval (y (Fin.last r)) (E l)) 0 := by
    funext i
    induction i using Fin.addCases with
    | left l =>
      rw [Fin.append_left, Fin.append_left, map_add, aeval_X,
        ← Polynomial.aeval_algHom_apply (aeval y), aeval_X]
    | right j => rw [Fin.append_right, Fin.append_right, Pi.zero_apply, Pi.zero_apply,
        _root_.map_zero]
  rw [splitSection, Matrix.map_mul, map_aeval_map_aeval, map_aeval_map_aeval, h2]
  simp only [aeval_X]
  rfl

/-- A matrix identity for the cocycle: `M A H B H' = M (A B) (B⁻¹ H B) H'`. -/
theorem mul_mul_mul_eq {M A B Bi H H' : Matrix (Fin m) (Fin m) R} (hB : B * Bi = 1) :
    M * (A * H * (B * H')) = M * (A * B) * (Bi * H * B) * H' := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc B Bi, hB, Matrix.one_mul]

end Conjugate

section Split

variable {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] {m k : ℕ}
  (T : UnipotentTower κ m (1 + k)) {c : MvPolynomial (Fin m × Fin m) κ} {r : ℕ}
  {d : Fin r → ℕ} {α : Fin r → ℕ → κ} {χ : Fin r → MvPolynomial (Fin m × Fin m) κ}

/-- **Conjugation keeps the characters of the induction.** If `c = P (χ)` on the subtower, with
`P` anisotropic, then `χ (g⁻¹ * h * g) = χ (h)` for `g` in `T` and `h` in the subtower. -/
theorem aeval_inv_mul_mul_eq (hc : T.IsCharacter c) (hani : IsAnisotropic p d α)
    (hval : ∀ (R : Type u) [CommRing R] [Algebra κ R], ∀ h ∈ T.subtower.points R,
      aeval (entries h) c = additivePolyEval p d α fun l => aeval (entries h) (χ l))
    {R : Type u} [CommRing R] [Algebra κ R] {g h : Matrix (Fin m) (Fin m) R}
    (hg : g ∈ T.points R) (hh : h ∈ T.subtower.points R) (l : Fin r) :
    aeval (entries (g⁻¹ * h * g)) (χ l) = aeval (entries h) (χ l) := by
  obtain ⟨x, rfl⟩ := hg
  obtain ⟨y, rfl⟩ := hh
  let G : Matrix (Fin m) (Fin m) (MvPolynomial (Fin (1 + k) ⊕ Fin k) κ) :=
    T.S.map (aeval fun i => X (Sum.inl i))
  let H : Matrix (Fin m) (Fin m) (MvPolynomial (Fin (1 + k) ⊕ Fin k) κ) :=
    T.subtower.S.map (aeval fun j => X (Sum.inr j))
  have hG : G ∈ T.points _ := ⟨_, rfl⟩
  have hH : H ∈ T.subtower.points _ := ⟨_, rfl⟩
  have hGu : IsLowerUnitriangular G := isLowerUnitriangular_of_mem_points hG
  have hGi := inv_mem_points T hG
  have hH1 := (T.mem_subtower_points.1 hH).1
  have hGH := T.inv_mul_mul_mem_subtower hG hH
  have hGmap : ∀ (S : Type u) [CommRing S] [Algebra κ S] (x : Fin (1 + k) → S) (y : Fin k → S),
      G.map (aeval (Sum.elim x y)) = T.S.map (aeval x) := by
    intro S _ _ x y
    rw [map_aeval_map_aeval]
    simp only [aeval_X, Sum.elim_inl]
  have hHmap : ∀ (S : Type u) [CommRing S] [Algebra κ S] (x : Fin (1 + k) → S) (y : Fin k → S),
      H.map (aeval (Sum.elim x y)) = T.subtower.S.map (aeval y) := by
    intro S _ _ x y
    rw [map_aeval_map_aeval]
    simp only [aeval_X, Sum.elim_inr]
  have hmap : ∀ (S : Type u) [CommRing S] [Algebra κ S] (x : Fin (1 + k) → S) (y : Fin k → S),
      (G⁻¹ * H * G).map (aeval (Sum.elim x y)) =
        (T.S.map (aeval x))⁻¹ * T.subtower.S.map (aeval y) * T.S.map (aeval x) := by
    intro S _ _ x y
    rw [Matrix.map_mul, Matrix.map_mul, ← map_inv_of_isLowerUnitriangular _ hGu, hGmap, hHmap]
  have hP : additivePolyEval p d α
      (fun l => aeval (entries (G⁻¹ * H * G)) (χ l) - aeval (entries H) (χ l)) = 0 := by
    refine (additivePolyEval_sub d α (fun l => aeval (entries (G⁻¹ * H * G)) (χ l))
      (fun l => aeval (entries H) (χ l))).trans ?_
    rw [← hval _ _ hGH, ← hval _ _ hH, hc _ _ (mul_mem_points hGi hH1) _ hG, hc _ _ hGi _ hH1,
      hc.aeval_inv hG]
    ring
  have hcc : ∀ l, constantCoeff
      (aeval (entries (G⁻¹ * H * G)) (χ l) - aeval (entries H) (χ l)) = 0 := by
    intro l
    have hz : (0 : Fin (1 + k) ⊕ Fin k → κ) = Sum.elim (0 : Fin (1 + k) → κ) (0 : Fin k → κ) :=
      funext fun i => by cases i <;> rfl
    have h0 : ∀ q : MvPolynomial (Fin (1 + k) ⊕ Fin k) κ,
        constantCoeff q = aeval (0 : Fin (1 + k) ⊕ Fin k → κ) q := fun q => by
      rw [aeval_zero]
      rfl
    rw [h0, map_sub, aeval_entries_map, aeval_entries_map, hz, hmap, hHmap, T.map_zero,
      T.subtower.map_zero, inv_one, Matrix.one_mul, Matrix.mul_one, sub_self]
  have hf := anisotropicKernelConstant κ r d α hani (Fin (1 + k) ⊕ Fin k)
    (fun l => aeval (entries (G⁻¹ * H * G)) (χ l) - aeval (entries H) (χ l)) hP hcc
  have h1 := congrFun hf l
  simp only [Pi.zero_apply] at h1
  rw [sub_eq_zero] at h1
  have h2 := congrArg (aeval (Sum.elim x y)) h1
  rwa [aeval_entries_map, aeval_entries_map, hmap, hHmap] at h2

/-- **The cocycle is a coboundary.** There are polynomials `E` without constant term with
`χ (S (a + a', 0)⁻¹ * S (a, 0) * S (a', 0)) = E (a + a') - E (a) - E (a')`. -/
theorem exists_coboundary (hc : T.IsCharacter c) (hani : IsAnisotropic p d α)
    (hχ : ∀ l, T.subtower.IsCharacter (χ l))
    (hval : ∀ (R : Type u) [CommRing R] [Algebra κ R], ∀ h ∈ T.subtower.points R,
      aeval (entries h) c = additivePolyEval p d α fun l => aeval (entries h) (χ l)) :
    ∃ E : Fin r → Polynomial κ, (∀ l, (E l).coeff 0 = 0) ∧
      ∀ (R : Type u) [CommRing R] [Algebra κ R] (a a' : R) (l : Fin r),
        aeval (entries ((T.firstPoint (a + a'))⁻¹ * (T.firstPoint a * T.firstPoint a'))) (χ l) =
          Polynomial.aeval (a + a') (E l) - Polynomial.aeval a (E l) -
            Polynomial.aeval a' (E l) := by
  have hcw : ∀ (R : Type u) [CommRing R] [Algebra κ R] (a a' : R),
      aeval (entries ((T.firstPoint (a + a'))⁻¹ * (T.firstPoint a * T.firstPoint a'))) c =
        Polynomial.aeval a (T.firstValue c) + Polynomial.aeval a' (T.firstValue c) -
          Polynomial.aeval (a + a') (T.firstValue c) := by
    intro R _ _ a a'
    have h0 := T.firstPoint_mem (a + a')
    rw [hc R _ (inv_mem_points T h0) _ (mul_mem_points (T.firstPoint_mem a) (T.firstPoint_mem a')),
      hc R _ (T.firstPoint_mem a) _ (T.firstPoint_mem a'), hc.aeval_inv h0, aeval_firstValue,
      aeval_firstValue, aeval_firstValue]
    ring
  have hW := T.firstCocycle_mem (X 0 : MvPolynomial (Fin 2) κ) (X 1)
  have hP : additivePolyEval p d α (fun l => aeval (entries ((T.firstPoint
      (X 0 + X 1 : MvPolynomial (Fin 2) κ))⁻¹ * (T.firstPoint (X 0) * T.firstPoint (X 1)))) (χ l)) =
      Polynomial.aeval (X 0 + X 1 : MvPolynomial (Fin 2) κ) (-T.firstValue c) -
        Polynomial.aeval (X 0) (-T.firstValue c) - Polynomial.aeval (X 1) (-T.firstValue c) := by
    rw [← hval _ _ hW, hcw, map_neg, map_neg, map_neg]
    ring
  have hcc : ∀ l, constantCoeff (aeval (entries ((T.firstPoint
      (X 0 + X 1 : MvPolynomial (Fin 2) κ))⁻¹ * (T.firstPoint (X 0) * T.firstPoint (X 1)))) (χ l)) =
      0 := by
    intro l
    have h0 : ∀ q : MvPolynomial (Fin 2) κ, constantCoeff q = aeval (0 : Fin 2 → κ) q := fun q => by
      rw [aeval_zero]
      rfl
    rw [h0, aeval_entries_map, T.firstCocycle_map, aeval_X, aeval_X, Pi.zero_apply,
      Pi.zero_apply, add_zero, firstPoint_zero, inv_one, Matrix.one_mul, Matrix.one_mul]
    exact (hχ l).aeval_one_eq_zero
  obtain ⟨E, hE0, hE⟩ := cocycleIsCoboundary κ r d α hani _ (-T.firstValue c) hP hcc
  refine ⟨E, hE0, fun R _ _ a a' l => ?_⟩
  have h := congrArg (aeval ![a, a']) (hE l)
  beta_reduce at h
  rw [aeval_entries_map, T.firstCocycle_map, map_sub, map_sub,
    ← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply,
    ← Polynomial.aeval_algHom_apply] at h
  simpa only [map_add, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] using h

/-- **The new characters.** The polynomials `χ (S (x₀ g, 0)⁻¹ * g) - E (x₀ g)` are characters
of `T`. -/
theorem isCharacter_splitChar (hc : T.IsCharacter c) (hani : IsAnisotropic p d α)
    (hval : ∀ (R : Type u) [CommRing R] [Algebra κ R], ∀ h ∈ T.subtower.points R,
      aeval (entries h) c = additivePolyEval p d α fun l => aeval (entries h) (χ l))
    (hχ : ∀ l, T.subtower.IsCharacter (χ l)) {E : Fin r → Polynomial κ}
    (hE : ∀ (R : Type u) [CommRing R] [Algebra κ R] (a a' : R) (l : Fin r),
      aeval (entries ((T.firstPoint (a + a'))⁻¹ * (T.firstPoint a * T.firstPoint a'))) (χ l) =
        Polynomial.aeval (a + a') (E l) - Polynomial.aeval a (E l) - Polynomial.aeval a' (E l))
    (l : Fin r) : T.IsCharacter (T.splitChar χ E l) := by
  intro R _ _ g hg g' hg'
  have hx := T.isCharacter_ξ_castAdd_one 0
  have hh := T.firstPoint_inv_mul_mem hg
  have hh' := T.firstPoint_inv_mul_mem hg'
  have e1 : g * g' = T.firstPoint (aeval (entries g) (T.ξ (Fin.castAdd k 0))) *
      ((T.firstPoint (aeval (entries g) (T.ξ (Fin.castAdd k 0))))⁻¹ * g) *
      (T.firstPoint (aeval (entries g') (T.ξ (Fin.castAdd k 0))) *
        ((T.firstPoint (aeval (entries g') (T.ξ (Fin.castAdd k 0))))⁻¹ * g')) := by
    rw [firstPoint_mul_inv_mul, firstPoint_mul_inv_mul]
  rw [aeval_splitChar, aeval_splitChar, aeval_splitChar, hx R _ hg _ hg', e1]
  generalize aeval (entries g) (T.ξ (Fin.castAdd k 0)) = a at hh ⊢
  generalize aeval (entries g') (T.ξ (Fin.castAdd k 0)) = a' at hh' ⊢
  generalize (T.firstPoint a)⁻¹ * g = h at hh ⊢
  generalize (T.firstPoint a')⁻¹ * g' = h' at hh' ⊢
  have hW := T.firstCocycle_mem a a'
  have hX := T.inv_mul_mul_mem_subtower (T.firstPoint_mem a') hh
  rw [mul_mul_mul_eq (T.firstPoint_isLowerUnitriangular a').mul_inv,
    hχ l R _ (mul_mem_points hW hX) _ hh', hχ l R _ hW _ hX,
    T.aeval_inv_mul_mul_eq hc hani hval (T.firstPoint_mem a') hh l, hE R a a' l]
  ring

/-- **The splitting step.** If `c` does not vanish on the subtower and splits there, then `c`
splits on `T`. -/
theorem isCharacterSplitting_of_split (hc : T.IsCharacter c) (hc0 : aeval (entries T.S) c ≠ 0)
    {e : ℕ} (hre : r + e = k) {T₁ : UnipotentTower κ m (r + e)} (hani : IsAnisotropic p d α)
    (hchar : ∀ l, T.subtower.IsCharacter (T₁.ξ (Fin.castAdd e l)))
    (hpts : ∀ (R : Type u) [CommRing R] [Algebra κ R], T₁.points R = T.subtower.points R ∧
      ∀ g ∈ T.subtower.points R, aeval (entries g) c =
        additivePolyEval p d α fun l => aeval (entries g) (T₁.ξ (Fin.castAdd e l))) :
    IsCharacterSplitting p T c := by
  have hval : ∀ (R : Type u) [CommRing R] [Algebra κ R], ∀ g ∈ T.subtower.points R,
      aeval (entries g) c =
        additivePolyEval p d α fun l => aeval (entries g) (T₁.ξ (Fin.castAdd e l)) :=
    fun R _ _ => (hpts R).2
  have hx := T.isCharacter_ξ_castAdd_one 0
  obtain ⟨E, hE0, hE⟩ := T.exists_coboundary hc hani hchar hval
  have hE00 : ∀ (R : Type u) [CommRing R] [Algebra κ R] (l : Fin r),
      Polynomial.aeval (0 : R) (E l) = 0 := fun R _ _ l => by
    rw [← Polynomial.coeff_zero_eq_aeval_zero', hE0, _root_.map_zero]
  have hsc := T.isCharacter_splitChar hc hani hval hchar hE
  have hT₁ : ∀ (R : Type u) [CommRing R] [Algebra κ R] (z : Fin (r + e) → R),
      T₁.S.map (aeval z) ∈ T.subtower.points R := fun R _ _ z => by
    rw [← (hpts R).1]
    exact ⟨z, rfl⟩
  -- The value of `c` in the new characters.
  have hcval : ∀ (R : Type u) [CommRing R] [Algebra κ R], ∀ g ∈ T.points R,
      aeval (entries g) c =
        additivePolyEval p d α (fun l => aeval (entries g) (T.splitChar
          (fun l => T₁.ξ (Fin.castAdd e l)) E l)) +
        Polynomial.aeval (aeval (entries g) (T.ξ (Fin.castAdd k 0)))
          (T.firstValue c + additivePolyEval p d α E) := by
    intro R _ _ g hg
    have hh := T.firstPoint_inv_mul_mem hg
    have hs := fun l => T.aeval_splitChar (fun l => T₁.ξ (Fin.castAdd e l)) E g l
    conv_lhs => rw [← T.firstPoint_mul_inv_mul (aeval (entries g) (T.ξ (Fin.castAdd k 0))) g]
    rw [hc R _ (T.firstPoint_mem _) _ (T.mem_subtower_points.1 hh).1]
    generalize aeval (entries g) (T.ξ (Fin.castAdd k 0)) = a at hh hs ⊢
    rw [show (fun l => aeval (entries g) (T.splitChar (fun l => T₁.ξ (Fin.castAdd e l)) E l)) =
        (fun l => aeval (entries ((T.firstPoint a)⁻¹ * g)) (T₁.ξ (Fin.castAdd e l))) -
          fun l => Polynomial.aeval a (E l) from funext hs, additivePolyEval_sub,
      hval R _ hh, ← aeval_firstValue, map_add, map_additivePolyEval (Polynomial.aeval a)]
    ring
  -- The remaining polynomial in `x₀` is additive.
  have hβ : ∀ (R : Type u) [CommRing R] [Algebra κ R] (a a' : R),
      Polynomial.aeval (a + a') (T.firstValue c + additivePolyEval p d α E) =
        Polynomial.aeval a (T.firstValue c + additivePolyEval p d α E) +
          Polynomial.aeval a' (T.firstValue c + additivePolyEval p d α E) := by
    intro R _ _ a a'
    have h1 := T.firstPoint_mem a
    have h2 := T.firstPoint_mem a'
    have h := hcval R _ (mul_mem_points h1 h2)
    have hs : (fun l => aeval (entries (T.firstPoint a * T.firstPoint a'))
        (T.splitChar (fun l => T₁.ξ (Fin.castAdd e l)) E l)) =
        (fun l => aeval (entries (T.firstPoint a))
          (T.splitChar (fun l => T₁.ξ (Fin.castAdd e l)) E l)) +
        fun l => aeval (entries (T.firstPoint a'))
          (T.splitChar (fun l => T₁.ξ (Fin.castAdd e l)) E l) :=
      funext fun l => hsc l R _ h1 _ h2
    rw [hc R _ h1 _ h2, hcval R _ h1, hcval R _ h2, hx R _ h1 _ h2, aeval_firstPoint,
      aeval_firstPoint, hs, additivePolyEval_add] at h
    linear_combination -h
  obtain ⟨D, b, hD⟩ := exists_eq_sum_X_pow_of_additive (p := p)
    (T.firstValue c + additivePolyEval p d α E) (hβ _ _ _)
  -- The section of the new characters.
  have hQ : T.IsSection (T.splitChars (fun l => T₁.ξ (Fin.castAdd e l)) E)
      (T.splitSection T₁ E) := by
    refine ⟨fun R _ _ y => ?_, fun R _ _ y i => ?_, ?_⟩
    · rw [splitSection_map_aeval]
      exact mul_mem_points (T.firstPoint_mem _) (T.mem_subtower_points.1 (hT₁ R _)).1
    · rw [splitSection_map_aeval]
      have hh := T.mem_subtower_points.1 (hT₁ R (Fin.append (fun l => y (Fin.castSucc l) +
        Polynomial.aeval (y (Fin.last r)) (E l)) 0))
      have hx0 : aeval (entries (T.firstPoint (y (Fin.last r)) * T₁.S.map (aeval
          (Fin.append (fun l => y (Fin.castSucc l) + Polynomial.aeval (y (Fin.last r)) (E l))
            0)))) (T.ξ (Fin.castAdd k 0)) = y (Fin.last r) := by
        rw [hx R _ (T.firstPoint_mem _) _ hh.1, aeval_firstPoint, hh.2, add_zero]
      cases i using Fin.lastCases with
      | last => rw [splitChars_last, hx0]
      | cast j =>
        rw [splitChars_castSucc, aeval_splitChar, hx0, ← Matrix.mul_assoc,
          (T.firstPoint_isLowerUnitriangular _).inv_mul, Matrix.one_mul, aeval_entries_ξ,
          Fin.append_left, add_sub_cancel_right]
    · have hz : Fin.append (fun l => (0 : Fin (r + 1) → κ) (Fin.castSucc l) +
          Polynomial.aeval ((0 : Fin (r + 1) → κ) (Fin.last r)) (E l)) (0 : Fin e → κ) = 0 := by
        funext i
        induction i using Fin.addCases with
        | left l => rw [Fin.append_left, Pi.zero_apply, Pi.zero_apply, hE00, add_zero,
            Pi.zero_apply]
        | right j => rw [Fin.append_right, Pi.zero_apply, Pi.zero_apply]
      rw [splitSection_map_aeval, hz, Pi.zero_apply, firstPoint_zero, T₁.map_zero, Matrix.one_mul]
  have hχt : ∀ i, T.IsCharacter (T.splitChars (fun l => T₁.ξ (Fin.castAdd e l)) E i) := by
    intro i
    cases i using Fin.lastCases with
    | last => rw [splitChars_last]; exact hx
    | cast j => rw [splitChars_castSucc]; exact hsc j
  -- The kernel of the new characters.
  have hsplit0 : ∀ (R : Type u) [CommRing R] [Algebra κ R] (g : Matrix (Fin m) (Fin m) R)
      (l : Fin r), aeval (entries g) (T.ξ (Fin.castAdd k 0)) = 0 →
      aeval (entries g) (T.splitChar (fun l => T₁.ξ (Fin.castAdd e l)) E l) =
        aeval (entries g) (T₁.ξ (Fin.castAdd e l)) := fun R _ _ g l h0 => by
    rw [aeval_splitChar, h0, firstPoint_zero, inv_one, Matrix.one_mul, hE00, sub_zero]
  have hK : ∀ (R : Type u) [CommRing R] [Algebra κ R], T₁.subtower.points R =
      {g ∈ T.points R | ∀ i, aeval (entries g)
        (T.splitChars (fun l => T₁.ξ (Fin.castAdd e l)) E i) = 0} := by
    intro R _ _
    rw [subtower_points, (hpts R).1]
    ext g
    simp only [Set.mem_ofPred_eq]
    rw [mem_subtower_points, Fin.forall_fin_succ', splitChars_last]
    simp only [splitChars_castSucc]
    constructor
    · rintro ⟨⟨hg, h0⟩, h⟩
      exact ⟨hg, fun l => by rw [hsplit0 R g l h0, h l], h0⟩
    · rintro ⟨hg, h, h0⟩
      exact ⟨⟨hg, h0⟩, fun l => by rw [← hsplit0 R g l h0]; exact h l⟩
  refine isCharacterSplitting_of_section hQ hχt hK (by omega) (Fin.snoc (α := fun _ => ℕ) d D)
    (Fin.snoc (α := fun _ => ℕ → κ) α b) (fun R _ _ g hg => ?_) hc0
  rw [hcval R g hg, hD]
  simp only [additivePolyEval, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
    splitChars_castSucc, splitChars_last, map_sum, map_mul, Polynomial.aeval_C, map_pow,
    Polynomial.aeval_X]

/-- **The induction step.** A character of a tower of length `1 + k` that is nonzero at the
generic point splits, if characters of the subtower do. -/
theorem isCharacterSplitting_one_add (hc : T.IsCharacter c) (hc0 : aeval (entries T.S) c ≠ 0)
    (ih : ∀ c' : MvPolynomial (Fin m × Fin m) κ, T.subtower.IsCharacter c' →
      aeval (entries T.subtower.S) c' ≠ 0 → IsCharacterSplitting p T.subtower c') :
    IsCharacterSplitting p T c := by
  by_cases hc1 : aeval (entries T.subtower.S) c = 0
  · exact T.isCharacterSplitting_of_aeval_subtower_eq_zero hc hc1 hc0
  · have hcs : T.subtower.IsCharacter c := fun R _ _ g hg h hh =>
      hc R g (T.mem_subtower_points.1 hg).1 h (T.mem_subtower_points.1 hh).1
    obtain ⟨r, e, T₁, d, α, -, hre, hani, hchar, hpts⟩ := ih c hcs hc1
    exact T.isCharacterSplitting_of_split hc hc0 hre hani hchar hpts

end Split

end UnipotentTower

/-- **The input `CharacterSplitting p` holds.** Every character of a unipotent tower that is
nonzero at the generic point splits. -/
theorem characterSplitting {p : ℕ} [Fact p.Prime] : CharacterSplitting.{u} p := by
  intro κ _ _ m n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro T c hc hc0
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact absurd (UnipotentTower.aeval_entries_S_eq_zero_of_isCharacter hc) hc0
    · obtain ⟨k, rfl⟩ : ∃ k, n = 1 + k := ⟨n - 1, by omega⟩
      exact T.isCharacterSplitting_one_add hc hc0 fun c' => ih k (by omega) T.subtower c'

/-- **Wound transporters are bounded.** Every lower unitriangular transporter between the spans
of two embeddings of a wound set has entries of absolute value at most `1`. -/
theorem unitriangularNormLeOneOfWound {p : ℕ} [Fact p.Prime] :
    UnitriangularNormLeOneOfWound.{u} p :=
  unitriangularNormLeOneOfWound_of_inputs towersAndMonicBases characterVanishingOnStabilizer
    characterSplitting anisotropicNormPreserving

end Wound

end Singularity
