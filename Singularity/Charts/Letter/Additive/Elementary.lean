/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.Additive.CharacterRelations

/-!
# Division of p-polynomials and elementary maps of vector groups

Statement C, issue #1435 (R1 block B3.3). Over an algebraically closed field of characteristic
`p`, a coefficient list `f` divides on the left by a nonzero list `b`: `f` is the composite of `b`
with some `q`, plus a list of smaller degree than `b`. The elementary map for `i ≠ j` and `q` adds
`q (z j)` to coordinate `i` of a vector `z`. It is an injective homomorphism of vector groups, a
character after it is again a character, and it keeps subgroups connected.

A character that takes finitely many values on a connected subgroup vanishes on it, so a
coordinate on which a nonzero p-polynomial vanishes is zero on the whole subgroup. Shifting an
algebraically independent tuple by constants keeps it algebraically independent.

* `exists_eq_additiveComp_add`: division on the left.
* `elementaryMatrix`, `toAdd_additivePolyMatrixHom_elementaryMatrix`,
  `characterEval_additivePolyMatrixHom_elementaryMatrix` and
  `additivePolyMatrixHom_elementaryMatrix_injective`: the elementary maps.
* `coeff_additiveComp_monomial_add`: the coefficient of `c X^D ∘ q` at `D + n`.
* `coeff_additiveComp_monomial_one` and `characterEval_pow_frobenius`: raising a character to a
  power of `p`.
* `isConnectedSubgroup_map_additivePolyMatrixHom`: matrices of p-polynomials keep subgroups
  connected.
* `characterEval_eq_zero_of_finite` and `toAdd_eq_zero_of_additivePolyEval_eq_zero`: characters
  with finitely many values.
* `algebraicIndependent_add_algebraMap`: shifting by constants.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

namespace Singularity.Charts.Letter

open Set Polynomial Dimension

universe u v w w'

theorem additivePolyEval_one {κ : Type v} [Field κ] (p : ℕ) (x : κ) :
    additivePolyEval p 1 x = x := by
  rw [← C_1, additivePolyEval_C, one_mul]

section Division

variable (p : ℕ) {κ : Type v} [Field κ] [IsAlgClosed κ] [hp : Fact p.Prime] [CharP κ p]

/-- Division on the left by a nonzero coefficient list: `f` is the composite of `b` with some `q`,
plus a list of smaller degree than `b`. -/
theorem exists_eq_additiveComp_add {b : κ[X]} (hb : b ≠ 0) (f : κ[X]) :
    ∃ q r : κ[X], f = additiveComp p b q + r ∧ r.degree < b.degree := by
  have hb' : (⊥ : WithBot ℕ) < b.degree := bot_lt_iff_ne_bot.2 (mt degree_eq_bot.1 hb)
  suffices key : ∀ N, ∀ f : κ[X], f.natDegree = N →
      ∃ q r : κ[X], f = additiveComp p b q + r ∧ r.degree < b.degree from key _ f rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro f h
  by_cases hlt : f.degree < b.degree
  · exact ⟨0, f, by rw [additiveComp_zero_right, zero_add], hlt⟩
  have hf : f ≠ 0 := fun h0 => hlt (by rw [h0, degree_zero]; exact hb')
  have hle : b.natDegree ≤ N := h ▸ natDegree_le_natDegree (not_lt.1 hlt)
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (f.leadingCoeff / b.leadingCoeff)
    (pow_pos hp.out.pos b.natDegree)
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_pow (pow_ne_zero _ hp.out.ne_zero), eq_comm, div_eq_zero_iff] at hc
    exact hc.elim (leadingCoeff_ne_zero.2 hf) (leadingCoeff_ne_zero.2 hb)
  set q₀ : κ[X] := monomial (N - b.natDegree) c with hq₀def
  have hq₀ : q₀ ≠ 0 := fun h0 => hc0 (by simpa [q₀] using h0)
  have hd : (additiveComp p b q₀).natDegree = N := by
    rw [natDegree_additiveComp p hb hq₀, natDegree_monomial_eq _ hc0]
    omega
  have hlc : (additiveComp p b q₀).leadingCoeff = f.leadingCoeff := by
    rw [leadingCoeff_additiveComp, leadingCoeff_monomial, hc]
    field_simp [leadingCoeff_ne_zero.2 hb]
  have hdeg : (f - additiveComp p b q₀).degree < f.degree := by
    refine degree_sub_lt_left ?_ hf hlc.symm
    rw [degree_eq_natDegree hf, degree_eq_natDegree (additiveComp_ne_zero p hb hq₀), hd, h]
  by_cases h0 : f - additiveComp p b q₀ = 0
  · refine ⟨q₀, 0, ?_, by rw [degree_zero]; exact hb'⟩
    rw [add_zero, ← sub_eq_zero, h0]
  obtain ⟨q, r, e, hr⟩ := ih _ (h ▸ natDegree_lt_natDegree h0 hdeg) _ rfl
  refine ⟨q₀ + q, r, ?_, hr⟩
  rw [additiveComp_add_right]
  linear_combination e

end Division

section Elementary

variable (p : ℕ) {κ : Type v} [Field κ] {ι : Type w} [Fintype ι] [DecidableEq ι]

/-- The matrix of the elementary map that adds `q (z j)` to coordinate `i`. -/
noncomputable def elementaryMatrix (i j : ι) (q : κ[X]) : ι → ι → κ[X] :=
  fun k => Pi.single k 1 + if k = i then Pi.single j q else 0

theorem characterEval_elementaryMatrix (i j : ι) (q : κ[X]) (k : ι) (z : ι → κ) :
    characterEval p (elementaryMatrix i j q k) z =
      z k + if k = i then additivePolyEval p q (z j) else 0 := by
  unfold elementaryMatrix
  split_ifs
  · rw [characterEval_add_left, characterEval_single_left, characterEval_single_left,
      additivePolyEval_one]
  · rw [add_zero, characterEval_single_left, additivePolyEval_one, add_zero]

variable [Fact p.Prime] [CharP κ p]

theorem toAdd_additivePolyMatrixHom_elementaryMatrix (i j : ι) (q : κ[X])
    (z : Multiplicative (ι → κ)) :
    Multiplicative.toAdd (additivePolyMatrixHom p (elementaryMatrix i j q) z) =
      Multiplicative.toAdd z + Pi.single i (additivePolyEval p q (Multiplicative.toAdd z j)) := by
  funext k
  rw [toAdd_additivePolyMatrixHom, characterEval_elementaryMatrix, Pi.add_apply]
  split_ifs with hk
  · subst hk
    rw [Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hk, add_zero]

/-- A character after the elementary map for `i`, `j` and `q` is the character with `χ i ∘ q`
added at coordinate `j`. -/
theorem characterEval_additivePolyMatrixHom_elementaryMatrix (χ : ι → κ[X]) (i j : ι) (q : κ[X])
    (z : Multiplicative (ι → κ)) :
    characterEval p χ (Multiplicative.toAdd (additivePolyMatrixHom p (elementaryMatrix i j q) z)) =
      characterEval p (χ + Pi.single j (additiveComp p (χ i) q)) (Multiplicative.toAdd z) := by
  rw [toAdd_additivePolyMatrixHom_elementaryMatrix, characterEval_add_right,
    characterEval_single_right, characterEval_add_left, characterEval_single_left,
    additivePolyEval_additiveComp]

omit [Fact p.Prime] [CharP κ p] in
theorem additiveComp_monomial_one_left (k : ℕ) (b : κ[X]) :
    additiveComp p (monomial k 1) b = b.sum fun j d => monomial (k + j) (d ^ p ^ k) := by
  unfold additiveComp
  rw [sum_monomial_index]
  · simp only [one_mul]
  · simp [Polynomial.sum_def]

omit [CharP κ p] in
/-- The coefficient of `c X^D ∘ q` at `D + n` is `c * (q.coeff n) ^ p ^ D`. -/
theorem coeff_additiveComp_monomial_add (D n : ℕ) (c : κ) (q : κ[X]) :
    (additiveComp p (monomial D c) q).coeff (D + n) = c * q.coeff n ^ p ^ D := by
  rw [additiveComp, sum_monomial_index _ _ (by simp [Polynomial.sum_def]), Polynomial.sum_def,
    finsetSum_coeff, Finset.sum_eq_single n (fun j _ hj => by
      rw [coeff_monomial]; exact ite_eq_right (by omega)) (fun hn => by
      rw [notMem_support_iff.1 hn, coeff_monomial_same,
        zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), mul_zero]), coeff_monomial_same]

omit [CharP κ p] in
/-- Composing on the left with `X ^ p ^ k` raises the coefficients to the power `p ^ k` and shifts
them by `k`. -/
theorem coeff_additiveComp_monomial_one (k n : ℕ) (b : κ[X]) :
    (additiveComp p (monomial k 1) b).coeff (k + n) = b.coeff n ^ p ^ k := by
  rw [coeff_additiveComp_monomial_add, one_mul]

theorem natDegree_additiveComp_monomial_one_le (k : ℕ) (b : κ[X]) :
    (additiveComp p (monomial k 1) b).natDegree ≤ k + b.natDegree :=
  (natDegree_additiveComp_le p _ b).trans (Nat.add_le_add_right (natDegree_monomial_le 1) _)

omit [DecidableEq ι] in
/-- Composing every coordinate of a character with `X ^ p ^ k` raises its values to the power
`p ^ k`. -/
theorem characterEval_pow_frobenius (k : ℕ) (χ : ι → κ[X]) (z : ι → κ) :
    characterEval p (fun i => additiveComp p (monomial k 1) (χ i)) z =
      characterEval p χ z ^ p ^ k := by
  rw [characterEval_additiveComp, additivePolyEval_monomial, one_mul]

theorem additivePolyMatrixHom_elementaryMatrix_injective {i j : ι} (hij : i ≠ j) (q : κ[X]) :
    Function.Injective (additivePolyMatrixHom p (elementaryMatrix i j q)) := by
  intro z w h
  have h' := congrArg Multiplicative.toAdd h
  rw [toAdd_additivePolyMatrixHom_elementaryMatrix,
    toAdd_additivePolyMatrixHom_elementaryMatrix] at h'
  have hj : Multiplicative.toAdd z j = Multiplicative.toAdd w j := by
    simpa [Pi.single_eq_of_ne hij.symm] using congrFun h' j
  rw [hj] at h'
  exact multiplicativePi_ext fun k => congrFun (add_right_cancel h') k

end Elementary

section Connected

variable {L : Type u} {κ : Type v} [Field L] [Field κ] [Algebra L κ] [IsAlgClosed κ] (p : ℕ)
  [Fact p.Prime] [CharP κ p] {ι : Type w} [Fintype ι] {ι' : Type w'} [Fintype ι']

/-- A matrix of p-polynomials maps a connected subgroup onto a connected subgroup. -/
theorem isConnectedSubgroup_map_additivePolyMatrixHom
    (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ)
    {C : Subgroup (Multiplicative (ι → κ))}
    (hC : IsConnectedSubgroup (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) C)
    (Φ : ι' → ι → κ[X]) :
    IsConnectedSubgroup (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ)
      (C.map (additivePolyMatrixHom p Φ)) := by
  set B : Set κ := ⋃ j, ⋃ i, range (Φ j i).coeff
  have hB : B.Finite := finite_iUnion fun j => finite_iUnion fun i => finite_range_coeff (Φ j i)
  have hΦ : ∀ j i, CoeffsMem B (Φ j i) := fun j i n =>
    mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨i, mem_range_self n⟩⟩
  exact isConnectedSubgroup_map (isHomogeneousAction_algebraicMatroid hinf) hasBoundedSupport_pi
    hC ((AlgebraicIndependent.matroid L κ).isRkFinite_of_finite hB) _
    fun σ hσ z => additivePolyMatrixHom_smul p hΦ hσ z

/-- A character that takes finitely many values on a connected subgroup vanishes on it. -/
theorem characterEval_eq_zero_of_finite
    (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ)
    {C : Subgroup (Multiplicative (ι → κ))}
    (hC : IsConnectedSubgroup (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) C) (χ : ι → κ[X])
    (hfin : ((fun c => characterEval p χ (Multiplicative.toAdd c)) '' (C : Set _)).Finite) :
    ∀ c ∈ C, characterEval p χ (Multiplicative.toAdd c) = 0 := by
  let Φ : Unit → ι → κ[X] := fun _ => χ
  have hD := isConnectedSubgroup_map_additivePolyMatrixHom p hinf hC Φ
  have hfin' : (↑(C.map (additivePolyMatrixHom p Φ)) : Set (Multiplicative (Unit → κ))).Finite := by
    refine (hfin.image fun t => Multiplicative.ofAdd fun _ : Unit => t).subset fun x hx => ?_
    obtain ⟨c, hc, rfl⟩ := Subgroup.mem_map.1 hx
    exact ⟨_, ⟨c, hc, rfl⟩, multiplicativePi_ext fun _ => rfl⟩
  have hbot := hD.eq_bot_of_finite (isHomogeneousAction_algebraicMatroid hinf)
    hasBoundedSupport_pi hfin'
  intro c hc
  have h1 := Subgroup.mem_map_of_mem (additivePolyMatrixHom p Φ) hc
  rw [hbot, Subgroup.mem_bot] at h1
  have h2 := congrFun (congrArg Multiplicative.toAdd h1) ()
  rwa [toAdd_additivePolyMatrixHom, toAdd_one, Pi.zero_apply] at h2

/-- If a nonzero p-polynomial vanishes at coordinate `i` of every element of a connected subgroup,
that coordinate is zero on the subgroup. -/
theorem toAdd_eq_zero_of_additivePolyEval_eq_zero
    (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ)
    {C : Subgroup (Multiplicative (ι → κ))}
    (hC : IsConnectedSubgroup (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) C) {i : ι}
    {a : κ[X]} (ha : a ≠ 0) (h : ∀ c ∈ C, additivePolyEval p a (Multiplicative.toAdd c i) = 0) :
    ∀ c ∈ C, Multiplicative.toAdd c i = 0 := by
  classical
  have e : ∀ z : ι → κ, characterEval p (Pi.single i 1) z = z i := fun z => by
    rw [characterEval_single_left, additivePolyEval_one]
  have key := characterEval_eq_zero_of_finite p hinf hC (Pi.single i 1)
    ((finite_setOf_additivePolyEval_eq p ha 0).subset fun x hx => by
      obtain ⟨c, hc, rfl⟩ := hx
      show additivePolyEval p a (characterEval p (Pi.single i 1) (Multiplicative.toAdd c)) = 0
      rw [e]
      exact h c hc)
  intro c hc
  exact (e _).symm.trans (key c hc)

end Connected

/-- Shifting an algebraically independent tuple by constants keeps it algebraically independent. -/
theorem algebraicIndependent_add_algebraMap {K : Type u} {κ : Type v} [Field K] [Field κ]
    [Algebra K κ] {σ : Type w} {a : σ → κ} (ha : AlgebraicIndependent K a) (c : σ → K) :
    AlgebraicIndependent K fun j => a j + algebraMap K κ (c j) := by
  have e : MvPolynomial.aeval (fun j => a j + algebraMap K κ (c j)) =
      (MvPolynomial.aeval a).comp (translatePoly c) := by
    refine MvPolynomial.algHom_ext fun j => ?_
    rw [AlgHom.comp_apply, translatePoly_X, map_add, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
      MvPolynomial.aeval_C]
  show Function.Injective _
  rw [e, AlgHom.coe_comp]
  exact Function.Injective.comp ha (translateAlgEquiv c).injective

end Singularity.Charts.Letter
