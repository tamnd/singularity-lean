/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.HomResidueIndep

/-!
# Laurent products of a residue independent family

This file is part of item PC.10 of the route for Statement P on issue #1432, step W3a of the codimension drop for the closure of a stratum (Volume 10, Theorem 11.9). Let `R` be a local ring and let `F_i / G_i`, `i < N`, be residue independent quotients of power series over `R` (`Singularity.MvPowerSeries.HomResidueIndep`). Write `y_i = F_i / G_i`. Let `K` be a `t × N` integer matrix whose rows are independent in the sense that `β ↦ ∑_j β_j K_j` is injective on vectors of natural numbers. Then the `t` Laurent monomials `∏_i y_i ^ K_{j,i}`, written as the quotients `(∏_i F_i ^ K⁺ G_i ^ K⁻) / (∏_i G_i ^ K⁺ F_i ^ K⁻)` with `K⁺` and `K⁻` the positive and negative parts of `K_{j,i}`, are again residue independent (`Singularity.MvPowerSeries.HomResidueIndep.laurent`). With the rows of `K` a basis of integer kernel vectors of the exponent matrix of the boundary components, this removes those components from a witness of the codimension in one step.

## The proof

Let `q` in `t` variables have a unit coefficient and degree at most `D` in each variable. Send the exponent `α` of `q` to the exponent `μ(α)` in `N` variables with `μ(α)_i = ∑_j (K⁺_{j,i} α_j + K⁻_{j,i} (D - α_j))`. Over the integers `μ(α) = α K + c` for a constant `c`, so `μ` is injective on the exponents of degree at most `D`, and the polynomial `Q` with `Q_μ(α) = q_α` still has a unit coefficient. Its degrees are at most `D' = D w`, where `w` is the sum of the absolute values of the entries of `K`. Term by term, the form of `Q` of degree `D'` for the old family is the form of `q` of degree `D` for the Laurent family times the fixed factor `∏_i G_i ^ (D' - D w_i)`, with `w_i` the sum of the absolute values of column `i`. The old form has a unit coefficient, so its image over the residue field is not zero, and neither is the image of the new form. No domain hypothesis is used.

## Main results

* `Singularity.MvPowerSeries.residueForm_laurentPoly`: the form of `Q` for the old family is the fixed factor times the form of `q` for the Laurent family.
* `Singularity.MvPowerSeries.HomResidueIndep.laurent`: Laurent products along an injective integer matrix keep residue independence.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open IsLocalRing

namespace Singularity

namespace MvPowerSeries

variable {σ R : Type*} [CommRing R] {N t : ℕ}

/-- The Laurent product of row `j` of `K`: `∏_i F_i ^ K⁺_{j,i} G_i ^ K⁻_{j,i}`. The denominator of the Laurent
monomial is the same product with `F` and `G` exchanged. -/
noncomputable def laurentProd (F G : Fin N → _root_.MvPowerSeries σ R) (K : Fin t → Fin N → ℤ) (j : Fin t) :
    _root_.MvPowerSeries σ R :=
  ∏ i, F i ^ (K j i).toNat * G i ^ (-K j i).toNat

/-- The sum of the absolute values of the entries of `K`. -/
def laurentWeight (K : Fin t → Fin N → ℤ) : ℕ :=
  ∑ i, ∑ j, ((K j i).toNat + (-K j i).toNat)

/-- The exponent map of the Laurent family: `μ(α)_i = ∑_j (K⁺_{j,i} α_j + K⁻_{j,i} (D - α_j))`. -/
noncomputable def laurentExp (K : Fin t → Fin N → ℤ) (D : ℕ) (α : Fin t →₀ ℕ) : Fin N →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => ∑ j, ((K j i).toNat * α j + (-K j i).toNat * (D - α j))

theorem laurentExp_apply (K : Fin t → Fin N → ℤ) (D : ℕ) (α : Fin t →₀ ℕ) (i : Fin N) :
    laurentExp K D α i = ∑ j, ((K j i).toNat * α j + (-K j i).toNat * (D - α j)) :=
  rfl

/-- Over the integers, for `α ≤ D`, the exponent map is `α ↦ α K` plus a constant. -/
theorem laurentExp_cast {K : Fin t → Fin N → ℤ} {D : ℕ} {α : Fin t →₀ ℕ} (hα : ∀ j, α j ≤ D) (i : Fin N) :
    (laurentExp K D α i : ℤ) = ∑ j, (α j : ℤ) * K j i + ∑ j, ((-K j i).toNat : ℤ) * D := by
  rw [laurentExp_apply, Nat.cast_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := Int.toNat_sub_toNat_neg (K j i)
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (hα j)]
  generalize ((K j i).toNat : ℤ) = a at h ⊢
  generalize ((-K j i).toNat : ℤ) = b at h ⊢
  generalize K j i = k at h ⊢
  subst h
  ring

/-- For `α ≤ D`, `μ(α)_i` plus the complementary exponent `∑_j (K⁻_{j,i} α_j + K⁺_{j,i} (D - α_j))` is `D w_i`. -/
theorem laurentExp_add_eq {K : Fin t → Fin N → ℤ} {D : ℕ} {α : Fin t →₀ ℕ} (hα : ∀ j, α j ≤ D) (i : Fin N) :
    laurentExp K D α i + ∑ j, ((-K j i).toNat * α j + (K j i).toNat * (D - α j)) =
      D * ∑ j, ((K j i).toNat + (-K j i).toNat) := by
  rw [laurentExp_apply, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_rhs => rw [← Nat.sub_add_cancel (hα j)]
  ring

/-- The weight `D w_i` of column `i` is at most `D w`. -/
theorem mul_colWeight_le (K : Fin t → Fin N → ℤ) (D : ℕ) (i : Fin N) :
    D * ∑ j, ((K j i).toNat + (-K j i).toNat) ≤ D * laurentWeight K :=
  Nat.mul_le_mul_left _ (Finset.single_le_sum (f := fun i => ∑ j, ((K j i).toNat + (-K j i).toNat))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))

/-- If the rows of `K` are independent, the exponent map is injective on the exponents of degree at most `D`. -/
theorem laurentExp_injOn {K : Fin t → Fin N → ℤ}
    (hK : ∀ β β' : Fin t →₀ ℕ, (∀ i, ∑ j, (β j : ℤ) * K j i = ∑ j, (β' j : ℤ) * K j i) → β = β') (D : ℕ) :
    Set.InjOn (laurentExp K D) {α | ∀ j, α j ≤ D} := by
  intro α hα α' hα' h
  refine hK α α' fun i => ?_
  have := congrArg (fun β : Fin N →₀ ℕ => (β i : ℤ)) h
  simp only [laurentExp_cast hα, laurentExp_cast hα'] at this
  exact add_right_cancel this

/-- The polynomial `Q` in `N` variables with `Q_μ(α) = q_α`. -/
noncomputable def laurentPoly (K : Fin t → Fin N → ℤ) (D : ℕ) (q : MvPolynomial (Fin t) R) :
    MvPolynomial (Fin N) R :=
  AddMonoidAlgebra.ofCoeff (Finsupp.mapDomain (laurentExp K D) q.coeff)

private theorem support_subset_le {q : MvPolynomial (Fin t) R} {D : ℕ} (hq : ∀ j, q.degreeOf j ≤ D) :
    (q.support : Set (Fin t →₀ ℕ)) ⊆ {α | ∀ j, α j ≤ D} :=
  fun α hα j => MvPolynomial.degreeOf_le_iff.1 (hq j) α hα

theorem coeff_laurentPoly {K : Fin t → Fin N → ℤ}
    (hK : ∀ β β' : Fin t →₀ ℕ, (∀ i, ∑ j, (β j : ℤ) * K j i = ∑ j, (β' j : ℤ) * K j i) → β = β') {D : ℕ}
    {q : MvPolynomial (Fin t) R} (hq : ∀ j, q.degreeOf j ≤ D) {α : Fin t →₀ ℕ} (hα : ∀ j, α j ≤ D) :
    (laurentPoly K D q).coeff (laurentExp K D α) = q.coeff α :=
  Finsupp.mapDomain_apply' _ q.coeff (support_subset_le hq) (laurentExp_injOn hK D) hα

theorem support_laurentPoly {K : Fin t → Fin N → ℤ}
    (hK : ∀ β β' : Fin t →₀ ℕ, (∀ i, ∑ j, (β j : ℤ) * K j i = ∑ j, (β' j : ℤ) * K j i) → β = β') {D : ℕ}
    {q : MvPolynomial (Fin t) R} (hq : ∀ j, q.degreeOf j ≤ D) :
    (laurentPoly K D q).support = q.support.image (laurentExp K D) :=
  Finsupp.mapDomain_support_of_injOn q.coeff ((laurentExp_injOn hK D).mono (support_subset_le hq))

/-- `Q` has degree at most `D' = D w` in each variable. -/
theorem degreeOf_laurentPoly_le {K : Fin t → Fin N → ℤ}
    (hK : ∀ β β' : Fin t →₀ ℕ, (∀ i, ∑ j, (β j : ℤ) * K j i = ∑ j, (β' j : ℤ) * K j i) → β = β') {D : ℕ}
    {q : MvPolynomial (Fin t) R} (hq : ∀ j, q.degreeOf j ≤ D) (i : Fin N) :
    (laurentPoly K D q).degreeOf i ≤ D * laurentWeight K := by
  rw [MvPolynomial.degreeOf_le_iff]
  intro m hm
  rw [support_laurentPoly hK hq, Finset.mem_image] at hm
  obtain ⟨α, hα, rfl⟩ := hm
  have hαD : ∀ j, α j ≤ D := fun j => MvPolynomial.degreeOf_le_iff.1 (hq j) α hα
  exact ((Nat.le_add_right _ _).trans (laurentExp_add_eq hαD i).le).trans (mul_colWeight_le K D i)

/-- One term of the form: the product for the old family at `μ(α)` and degree `D'` is the fixed factor
`∏_i G_i ^ (D' - D w_i)` times the product for the Laurent family at `α` and degree `D`. -/
private theorem prod_laurentExp (F G : Fin N → _root_.MvPowerSeries σ R) (K : Fin t → Fin N → ℤ) {D : ℕ}
    {α : Fin t →₀ ℕ} (hα : ∀ j, α j ≤ D) :
    ∏ i, F i ^ laurentExp K D α i * G i ^ (D * laurentWeight K - laurentExp K D α i) =
      (∏ i, G i ^ (D * laurentWeight K - D * ∑ j, ((K j i).toNat + (-K j i).toNat))) *
        ∏ j, laurentProd F G K j ^ α j * laurentProd G F K j ^ (D - α j) := by
  have hsub : ∀ i, D * laurentWeight K - laurentExp K D α i =
      (D * laurentWeight K - D * ∑ j, ((K j i).toNat + (-K j i).toNat)) +
        ∑ j, ((-K j i).toNat * α j + (K j i).toNat * (D - α j)) := by
    intro i
    have h1 := laurentExp_add_eq (K := K) hα i
    have h2 := mul_colWeight_le K D i
    revert h1 h2
    generalize laurentExp K D α i = a
    generalize D * laurentWeight K = E
    generalize D * ∑ j, ((K j i).toNat + (-K j i).toNat) = c
    generalize ∑ j, ((-K j i).toNat * α j + (K j i).toNat * (D - α j)) = b
    omega
  have hcol : ∀ i, ∏ j, (F i ^ (K j i).toNat * G i ^ (-K j i).toNat) ^ α j *
      (G i ^ (K j i).toNat * F i ^ (-K j i).toNat) ^ (D - α j) =
      F i ^ laurentExp K D α i * G i ^ ∑ j, ((-K j i).toNat * α j + (K j i).toNat * (D - α j)) := by
    intro i
    rw [laurentExp_apply, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    ring
  simp only [laurentProd, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  rw [Finset.prod_comm, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [hcol i, hsub i, pow_add]
  ring

/-- **The form of the Laurent family.** For `q` of degree at most `D` in each variable, the form of `Q` of degree
`D' = D w` for the family `F_i / G_i` is `∏_i G_i ^ (D' - D w_i)` times the form of `q` of degree `D` for the Laurent
family. -/
theorem residueForm_laurentPoly (F G : Fin N → _root_.MvPowerSeries σ R) {K : Fin t → Fin N → ℤ}
    (hK : ∀ β β' : Fin t →₀ ℕ, (∀ i, ∑ j, (β j : ℤ) * K j i = ∑ j, (β' j : ℤ) * K j i) → β = β') {D : ℕ}
    {q : MvPolynomial (Fin t) R} (hq : ∀ j, q.degreeOf j ≤ D) :
    residueForm F G (D * laurentWeight K) (laurentPoly K D q) =
      (∏ i, G i ^ (D * laurentWeight K - D * ∑ j, ((K j i).toNat + (-K j i).toNat))) *
        residueForm (laurentProd F G K) (laurentProd G F K) D q := by
  rw [residueForm, residueForm, support_laurentPoly hK hq,
    Finset.sum_image ((laurentExp_injOn hK D).mono (support_subset_le hq)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hαD : ∀ j, α j ≤ D := fun j => MvPolynomial.degreeOf_le_iff.1 (hq j) α hα
  rw [coeff_laurentPoly hK hq hαD, prod_laurentExp F G K hαD]
  ring

/-- **Laurent products.** Let `F_i / G_i`, `i < N`, be residue independent over a local ring, and let `K` be a
`t × N` integer matrix with `β ↦ ∑_j β_j K_j` injective on vectors of natural numbers. Then the `t` Laurent
monomials `∏_i (F_i / G_i) ^ K_{j,i}`, with numerators `laurentProd F G K` and denominators `laurentProd G F K`,
are residue independent. -/
theorem HomResidueIndep.laurent [IsLocalRing R] {F G : Fin N → _root_.MvPowerSeries σ R}
    (h : HomResidueIndep F G) (K : Fin t → Fin N → ℤ)
    (hK : ∀ β β' : Fin t →₀ ℕ, (∀ i, ∑ j, (β j : ℤ) * K j i = ∑ j, (β' j : ℤ) * K j i) → β = β') :
    HomResidueIndep (laurentProd F G K) (laurentProd G F K) := by
  intro D q hq hdeg
  obtain ⟨α₀, hα₀⟩ := hq
  have hα₀D : ∀ j, α₀ j ≤ D := fun j =>
    MvPolynomial.degreeOf_le_iff.1 (hdeg j) α₀ (Finsupp.mem_support_iff.2 hα₀.ne_zero)
  have hold := h (D * laurentWeight K) (laurentPoly K D q)
    ⟨laurentExp K D α₀, by rw [coeff_laurentPoly hK hdeg hα₀D]; exact hα₀⟩
    (degreeOf_laurentPoly_le hK hdeg)
  rw [exists_isUnit_coeff_iff, residueForm_laurentPoly F G hK hdeg, map_mul] at hold
  exact (exists_isUnit_coeff_iff _).2 (right_ne_zero_of_mul hold)

end MvPowerSeries

end Singularity
