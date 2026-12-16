/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.HenselFunClosure

/-!
# Henselian families of points

A map `T` from the points of `A` to the points of `B` is a **Henselian family** over `τ : B → A / I`
for the ideals `I` of `A` and `J` of `B` when every coordinate `π ↦ T π b` is a Henselian function
of `(A, I)` with any residue that reduces to `τ b`, and `τ` kills `J`. The two clauses are the
hypotheses `hT` and `hJτ` of `HenselFun.IsHenselFun.comp`, so a Henselian family sends admissible
points to admissible points and Henselian functions to Henselian functions.

Restriction along a ring hom `B → A` is a Henselian family, Henselian families compose, and a
Henselian family extends to polynomial rings over `B` when the new variables go to Henselian
functions. At an admissible point, a Henselian family has absolute value `1` on every element
whose reduction is a unit.

This is part of block B4 of route R1 for Statement C (issue #1435).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity.Charts.HenselFun

variable {κ : Type u} [Field κ]
variable {A B D : Type u} [CommRing A] [CommRing B] [CommRing D] {I : Ideal A} {J : Ideal B}
  {K : Ideal D}

/-- `T` is a **Henselian family** over `τ` for the ideals `I` and `J`: each coordinate of `T` is a
Henselian function of `(A, I)` with any residue that reduces to `τ` of the coordinate, and `τ`
kills `J`. The two clauses are the hypotheses `hT` and `hJτ` of `IsHenselFun.comp`. -/
def IsHenselFamily (I : Ideal A) (J : Ideal B)
    (T : (A →+* HahnSeries ℝ κ) → (B →+* HahnSeries ℝ κ)) (τ : B →+* A ⧸ I) : Prop :=
  (∀ b a, Ideal.Quotient.mk I a = τ b → IsHenselFun I (fun π => T π b) a) ∧ ∀ b ∈ J, τ b = 0

namespace IsHenselFamily

variable {T : (A →+* HahnSeries ℝ κ) → (B →+* HahnSeries ℝ κ)} {τ : B →+* A ⧸ I}

/-- **Restriction** along a ring hom `φ : B → A` that maps `J` into `I` is a Henselian family. -/
theorem ofRingHom (φ : B →+* A) (hφ : J ≤ I.comap φ) :
    IsHenselFamily (κ := κ) I J (fun π => π.comp φ) ((Ideal.Quotient.mk I).comp φ) := by
  refine ⟨fun b a h => (isHenselFun_apply (φ b)).of_sub_mem ?_, fun b hb => ?_⟩
  · exact (Ideal.Quotient.eq (I := I)).1 h.symm
  · exact Ideal.Quotient.eq_zero_iff_mem.2 (hφ hb)

/-- A Henselian family sends admissible points of `(A, I)` to admissible points of `(B, J)`. -/
theorem isAdmissiblePoint (h : IsHenselFamily I J T τ) {π : A →+* HahnSeries ℝ κ}
    (hπ : IsAdmissiblePoint I π) : IsAdmissiblePoint J (T π) :=
  (IsHenselFun.comp J T τ h.1 h.2).1 π hπ

/-- A Henselian function of `(B, J)` composed with a Henselian family is Henselian, with any
residue that reduces to `τ` of its residue. -/
theorem isHenselFun (h : IsHenselFamily I J T τ) {g : (B →+* HahnSeries ℝ κ) → HahnSeries ℝ κ}
    {b : B} {a : A} (hg : IsHenselFun J g b) (ha : Ideal.Quotient.mk I a = τ b) :
    IsHenselFun I (fun π => g (T π)) a :=
  (IsHenselFun.comp J T τ h.1 h.2).2 g b a hg ha

/-- A Henselian function of `(B, J)` composed with a Henselian family is Henselian for some
residue. -/
theorem exists_isHenselFun (h : IsHenselFamily I J T τ)
    {g : (B →+* HahnSeries ℝ κ) → HahnSeries ℝ κ} (hg : ∃ b, IsHenselFun J g b) :
    ∃ a, IsHenselFun I (fun π => g (T π)) a := by
  obtain ⟨b, hb⟩ := hg
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (I := I) (τ b)
  exact ⟨a, h.isHenselFun hb ha⟩

/-- **Composition.** Henselian families compose, over the residue map induced on `B / J`. -/
theorem comp {U : (B →+* HahnSeries ℝ κ) → (D →+* HahnSeries ℝ κ)} {υ : D →+* B ⧸ J}
    (hT : IsHenselFamily I J T τ) (hU : IsHenselFamily J K U υ) :
    IsHenselFamily I K (fun π => U (T π)) ((Ideal.Quotient.lift J τ hT.2).comp υ) := by
  refine ⟨fun c a ha => ?_, fun c hc => ?_⟩
  · obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (I := J) (υ c)
    refine hT.isHenselFun (hU.1 c b hb) ?_
    rw [ha, RingHom.comp_apply, ← hb, Ideal.Quotient.lift_mk]
  · rw [RingHom.comp_apply, hU.2 c hc, map_zero]

/-- **Polynomial extension.** A Henselian family extends to the polynomial ring over `B` in `n`
variables, sending the variables to Henselian functions `y` with residues `y₀`. -/
theorem eval₂Hom {n : ℕ} (h : IsHenselFamily I J T τ)
    (y : (A →+* HahnSeries ℝ κ) → Fin n → HahnSeries ℝ κ) (y₀ : Fin n → A)
    (hy : ∀ l, IsHenselFun I (fun π => y π l) (y₀ l)) :
    IsHenselFamily I (J.map (MvPolynomial.C : B →+* MvPolynomial (Fin n) B))
      (fun π => MvPolynomial.eval₂Hom (T π) (y π))
      (MvPolynomial.eval₂Hom τ fun l => Ideal.Quotient.mk I (y₀ l)) := by
  refine ⟨fun P a ha => IsHenselFun.eval₂ T τ h.1 y y₀ hy P a ha, fun P hP => ?_⟩
  have hle : J.map (MvPolynomial.C : B →+* MvPolynomial (Fin n) B) ≤
      RingHom.ker (MvPolynomial.eval₂Hom τ fun l => Ideal.Quotient.mk I (y₀ l)) := by
    refine Ideal.map_le_iff_le_comap.2 fun j hj => ?_
    rw [Ideal.mem_comap, RingHom.mem_ker, MvPolynomial.eval₂Hom_C]
    exact h.2 j hj
  exact RingHom.mem_ker.1 (hle hP)

/-- At an admissible point, a Henselian family has absolute value `1` on every element whose
reduction under `τ` is a unit. -/
theorem absVal_eq_one (h : IsHenselFamily I J T τ) {π : A →+* HahnSeries ℝ κ}
    (hπ : IsAdmissiblePoint I π) {b : B} (hb : IsUnit (τ b)) : absVal (T π b) = 1 := by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (I := I) (τ b)
  obtain ⟨a', ha'⟩ := Ideal.Quotient.mk_surjective (I := I) (↑hb.unit⁻¹ : A ⧸ I)
  have hI : a * a' - 1 ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, ha, ha',
      IsUnit.mul_val_inv, sub_self]
  have hlt : absVal (π a * π a' - 1) < absVal (1 : HahnSeries ℝ κ) := by
    rw [Valuation.map_one]
    simpa only [map_sub, map_mul, map_one] using hπ.2 _ hI
  have hprod := Valuation.map_eq_of_sub_lt _ hlt
  rw [Valuation.map_one, map_mul] at hprod
  have hpa : absVal (π a) = 1 :=
    le_antisymm (hπ.1 a) (hprod.symm.le.trans (mul_le_of_le_one_right zero_le (hπ.1 a')))
  exact (Valuation.map_eq_of_sub_lt _ ((h.1 b a ha).absVal_sub_lt_and_le_one hπ |>.1.trans_eq
    hpa.symm)).trans hpa

end IsHenselFamily

end Singularity.Charts.HenselFun
