/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.System.Grade
import Singularity.Charts.Proof.MoveCoeff

/-!
# Graded classes over `k` and their equivariant permutations

Block B3.2b of round R1 of Statement C (issue #1435), item T-3, part a. Over a point `P` over `k`,
the graded classes over `k` of `P` are the classes over `k` with the grade of the class of `P`.
This is the fibre of `grade` through the class of `P`, the set on which the group of the move
system acts by permutations. For item 2b-7: the fibre of the grade map of the move system through
`y₀ = mkPointClassOver P` is exactly `gradedClassesOver K P`, by definition.

The isometric `k`-automorphisms keeping the grade of `P` act on these classes, and the
graded-trivial ones (`Letter.Gp`) act transitively. The permutations commuting with them form the
group `Letter.equivariantPermsOver P`, and the stabilizer of the grade acts on it by conjugation,
since `Gp` is normal. When every coefficient of every value of `P` lies in a subfield `κ₀` of `κ`,
the automorphisms of `κ` over `κ₀` act on `Ω` coefficientwise, fix `P`, and so act on the
equivariant permutations. This is the action for which connected subgroups are taken.

## Main definitions

* `Letter.gradedClassesOver`, `Letter.basePt`: the graded classes over `k` of `P` and the class
  of `P` among them.
* `Letter.stabOver`: the isometric `k`-automorphisms keeping the grade of `P`.
* `Letter.equivariantPermsOver`: the permutations commuting with `Gp`, with the conjugation
  action of `stabOver`.
* `Letter.coeffAut`, `Letter.coeffAutRestrict`, `Letter.coeffMulDistribMulActionOver`: the
  coefficient action over `κ₀`.

## Main results

* `Letter.exists_Gp_smul_basePt`: `Gp` acts transitively on the graded classes over `k` of `P`.
* `Letter.equivariantPermsOver_ext`: an equivariant permutation is determined by its value at
  the class of `P`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Cardinal Pointwise

universe u

namespace Singularity.Charts.Letter

noncomputable section

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

variable {K : IntermediateField k (HahnSeries ℝ κ)}

/-! ### The graded classes over `k` of a point -/

variable (K) in
/-- The graded classes over `k` of `P`: the classes over `k` with the grade of the class of `P`. -/
def gradedClassesOver (P : pointsOver K) : Set (PointClassOver K) :=
  {y | grade y = grade (mkPointClassOver P)}

/-- The class of `P`, as a graded class over `k` of `P`. -/
def basePt (P : pointsOver K) : gradedClassesOver K P :=
  ⟨mkPointClassOver P, rfl⟩

/-- An automorphism fixing every value of `P` fixes the point `P`. -/
theorem smulPt_eq_self {P : pointsOver K} {g : isometricAut k κ}
    (hg : ∀ f, (g : Ω ≃ₐ[k] Ω) (P.1 f) = P.1 f) : smulPt g P = P :=
  Subtype.ext (AlgHom.ext hg)

variable (K) in
/-- The isometric `k`-automorphisms keeping the grade of the class of `P`. -/
def stabOver (P : pointsOver K) : Subgroup (isometricAut k κ) :=
  MulAction.stabilizer (isometricAut k κ) (grade (mkPointClassOver P))

theorem Gp_le_stabOver (P : pointsOver K) : Gp k κ ≤ stabOver K P := fun _ hg =>
  Gp_grade hg _

theorem mem_stabOver_of_fix {P : pointsOver K} {g : isometricAut k κ}
    (hg : ∀ f, (g : Ω ≃ₐ[k] Ω) (P.1 f) = P.1 f) : g ∈ stabOver K P := by
  change g • grade (mkPointClassOver P) = grade (mkPointClassOver P)
  rw [← grade_smul, smul_mkPointClassOver, smulPt_eq_self hg]

/-- The stabilizer of the grade acts on the graded classes over `k`. -/
instance stabOverMulAction (P : pointsOver K) :
    MulAction (stabOver K P) (gradedClassesOver K P) where
  smul s y := ⟨(s : isometricAut k κ) • (y : PointClassOver K), by
    change grade _ = _
    rw [grade_smul, y.2]
    exact s.2⟩
  one_smul y := Subtype.ext (one_smul _ (y : PointClassOver K))
  mul_smul s s' y := Subtype.ext (mul_smul (s : isometricAut k κ) s' (y : PointClassOver K))

theorem stabOver_smul_coe {P : pointsOver K} (s : stabOver K P) (y : gradedClassesOver K P) :
    ((s • y : gradedClassesOver K P) : PointClassOver K) = (s : isometricAut k κ) • y :=
  rfl

theorem smul_basePt_of_fix {P : pointsOver K} {s : stabOver K P}
    (hs : ∀ f, ((s : isometricAut k κ) : Ω ≃ₐ[k] Ω) (P.1 f) = P.1 f) : s • basePt P = basePt P :=
  Subtype.ext (by rw [stabOver_smul_coe, basePt, smul_mkPointClassOver, smulPt_eq_self hs])

/-- **Transitivity.** The graded-trivial automorphisms act transitively on the graded classes
over `k` of `P`. -/
theorem exists_Gp_smul_basePt {p : ℕ} [Fact p.Prime] [CharP k p] [IsAlgClosed κ]
    (h0 : ℵ₀ < Algebra.trdeg k κ) (P : pointsOver K) (y : gradedClassesOver K P) :
    ∃ g : stabOver K P, (g : isometricAut k κ) ∈ Gp k κ ∧ g • basePt P = y := by
  obtain ⟨g, hg, e⟩ := Gp_trans h0 _ _ y.2.symm
  exact ⟨⟨g, Gp_le_stabOver P hg⟩, hg, Subtype.ext e⟩

/-! ### Equivariant permutations -/

variable (K) in
/-- **The equivariant permutations.** The permutations of the graded classes over `k` of `P` that
commute with the graded-trivial automorphisms. -/
def equivariantPermsOver (P : pointsOver K) : Subgroup (Equiv.Perm (gradedClassesOver K P)) where
  carrier := {π | ∀ t : stabOver K P, (t : isometricAut k κ) ∈ Gp k κ → ∀ y, π (t • y) = t • π y}
  one_mem' _ _ _ := rfl
  mul_mem' {π π'} hπ hπ' t ht y := by
    change π (π' (t • y)) = t • π (π' y)
    rw [hπ' t ht, hπ t ht]
  inv_mem' {π} hπ t ht y := by
    change π.symm (t • y) = t • π.symm y
    rw [Equiv.symm_apply_eq, hπ t ht, Equiv.apply_symm_apply]

theorem equivariantPermsOver_apply_smul {P : pointsOver K} (γ : equivariantPermsOver K P)
    {t : stabOver K P} (ht : (t : isometricAut k κ) ∈ Gp k κ) (y : gradedClassesOver K P) :
    γ.1 (t • y) = t • γ.1 y :=
  γ.2 t ht y

/-- An equivariant permutation is determined by its value at the class of `P`. -/
theorem equivariantPermsOver_ext {p : ℕ} [Fact p.Prime] [CharP k p] [IsAlgClosed κ]
    (h0 : ℵ₀ < Algebra.trdeg k κ) {P : pointsOver K} {γ γ' : equivariantPermsOver K P}
    (h : γ.1 (basePt P) = γ'.1 (basePt P)) : γ = γ' :=
  Subtype.ext (Equiv.ext fun y => by
    obtain ⟨g, hg, rfl⟩ := exists_Gp_smul_basePt h0 P y
    rw [equivariantPermsOver_apply_smul γ hg, equivariantPermsOver_apply_smul γ' hg, h])

/-- Conjugation of a permutation of the graded classes over `k` by the stabilizer. -/
def conjPermOver {P : pointsOver K} (s : stabOver K P)
    (π : Equiv.Perm (gradedClassesOver K P)) : Equiv.Perm (gradedClassesOver K P) :=
  MulAction.toPermHom _ _ s * π * (MulAction.toPermHom _ _ s)⁻¹

theorem conjPermOver_apply {P : pointsOver K} (s : stabOver K P)
    (π : Equiv.Perm (gradedClassesOver K P)) (y : gradedClassesOver K P) :
    conjPermOver s π y = s • π (s⁻¹ • y) := by
  rw [conjPermOver, ← map_inv]
  rfl

theorem conjPermOver_mem {P : pointsOver K} (s : stabOver K P)
    {π : Equiv.Perm (gradedClassesOver K P)} (hπ : π ∈ equivariantPermsOver K P) :
    conjPermOver s π ∈ equivariantPermsOver K P := by
  intro t ht y
  have hu : ((s⁻¹ * t * s : stabOver K P) : isometricAut k κ) ∈ Gp k κ := by
    have := (Gp_normal (k := k) (κ := κ)).conj_mem _ ht ((s : isometricAut k κ)⁻¹)
    simpa [mul_assoc] using this
  have e : s⁻¹ • t • y = (s⁻¹ * t * s) • s⁻¹ • y := by
    rw [smul_smul, smul_smul, mul_assoc, mul_assoc, mul_inv_cancel, mul_one]
  rw [conjPermOver_apply, conjPermOver_apply, e, hπ _ hu, smul_smul, smul_smul]
  congr 1
  group

/-- **The stabilizer acts on the equivariant permutations by conjugation.** -/
instance stabOverMulDistribMulAction (P : pointsOver K) :
    MulDistribMulAction (stabOver K P) (equivariantPermsOver K P) where
  smul s π := ⟨conjPermOver s π, conjPermOver_mem s π.2⟩
  one_smul π := Subtype.ext <| by
    change conjPermOver 1 π.1 = π.1
    simp only [conjPermOver, map_one]
    group
  mul_smul s s' π := Subtype.ext <| by
    change conjPermOver (s * s') π.1 = conjPermOver s (conjPermOver s' π.1)
    simp only [conjPermOver, map_mul]
    group
  smul_mul s π π' := Subtype.ext <| by
    change conjPermOver s (π.1 * π'.1) = conjPermOver s π.1 * conjPermOver s π'.1
    simp only [conjPermOver]
    group
  smul_one s := Subtype.ext <| by
    change conjPermOver s 1 = 1
    simp only [conjPermOver]
    group

theorem coe_stabOver_smul {P : pointsOver K} (s : stabOver K P) (π : equivariantPermsOver K P) :
    ((s • π : equivariantPermsOver K P) : Equiv.Perm _) = conjPermOver s π :=
  rfl

/-! ### The coefficient action over a subfield -/

variable (κ₀ : IntermediateField k κ)

theorem coeff_algebraMap_mem (c : k) (r : ℝ) : (algebraMap k Ω c).coeff r ∈ κ₀ := by
  rw [HahnSeries.algebraMap_apply, HahnSeries.C_apply, HahnSeries.coeff_single]
  split_ifs
  · exact κ₀.algebraMap_mem c
  · exact zero_mem _

/-- **The coefficient action over `κ₀`.** The automorphisms of `κ` over `κ₀` act on `Ω`
coefficientwise, by isometric `k`-automorphisms. -/
def coeffAut : (κ ≃ₐ[κ₀] κ) →* isometricAut k κ where
  toFun τ := ⟨AlgEquiv.ofRingEquiv (f := coeffEquiv τ.toRingEquiv) fun c =>
    coeffEquiv_eq_self_of_coeff_mem τ (coeff_algebraMap_mem κ₀ c), isIsometric_coeffEquiv _⟩
  map_one' := Subtype.ext <| AlgEquiv.ext fun x => by ext r; rfl
  map_mul' _ _ := Subtype.ext <| AlgEquiv.ext fun x => by ext r; rfl

theorem coeffAut_apply (τ : κ ≃ₐ[κ₀] κ) (x : Ω) :
    ((coeffAut κ₀ τ : isometricAut k κ) : Ω ≃ₐ[k] Ω) x = coeffEquiv τ.toRingEquiv x :=
  rfl

variable (K)

/-- When every coefficient of every value of `P` lies in `κ₀`, the coefficient action fixes `P`,
so it lands in the stabilizer of the grade of `P`. -/
def coeffAutRestrict {P : pointsOver K} (hP : ∀ f : K, ∀ r, (P.1 f).coeff r ∈ κ₀) :
    (κ ≃ₐ[κ₀] κ) →* stabOver K P :=
  (coeffAut κ₀).codRestrict _ fun τ =>
    mem_stabOver_of_fix fun f => coeffEquiv_eq_self_of_coeff_mem τ (hP f)

variable {K κ₀}

theorem coeffAutRestrict_fix {P : pointsOver K} (hP : ∀ f : K, ∀ r, (P.1 f).coeff r ∈ κ₀)
    (τ : κ ≃ₐ[κ₀] κ) (f : K) :
    ((coeffAutRestrict K κ₀ hP τ : isometricAut k κ) : Ω ≃ₐ[k] Ω) (P.1 f) = P.1 f :=
  coeffEquiv_eq_self_of_coeff_mem τ (hP f)

variable (K κ₀) in
/-- **The coefficient action on the equivariant permutations.** When every coefficient of every
value of `P` lies in `κ₀`, the automorphisms of `κ` over `κ₀` act on the equivariant permutations
of the graded classes over `k` of `P`, by conjugation through the stabilizer of the grade. -/
abbrev coeffMulDistribMulActionOver {P : pointsOver K}
    (hP : ∀ f : K, ∀ r, (P.1 f).coeff r ∈ κ₀) :
    MulDistribMulAction (κ ≃ₐ[κ₀] κ) (equivariantPermsOver K P) :=
  MulDistribMulAction.compHom _ (coeffAutRestrict K κ₀ hP)

end

end Singularity.Charts.Letter
