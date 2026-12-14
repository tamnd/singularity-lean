/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Valuation.Basic
import Singularity.Flows.Additive

/-!
# Additive polynomials for the proof of Statement C

This file collects the facts on additive polynomials in characteristic `p` that the radius bound in the proof of Statement C uses (item SC1 of the plan on issue #1435). Ore's theorem, Theorem 5.4.2 of Volume 10, is proved in `Singularity/Flows/Additive.lean`, and the images of discs under additive polynomials over the model `Ω = κ((t^ℝ))`, Theorem 5.4.4, in `Singularity/Flows/AdditiveDiscs.lean`. Here we add what the proof of Statement C needs on top of them, over an arbitrary field of characteristic `p` and for an arbitrary valuation.

* The polynomial `P_W = ∏_{w ∈ W} (T - w)` of a finite additive subgroup `W` of a field `F` gets a name, `Singularity.subspacePoly W`. Its roots in `F` are exactly the elements of `W`, and it is the only monic polynomial of degree `|W|` that vanishes on `W`. So `W` is the root set of exactly one monic separable additive polynomial of degree `|W|` (`Singularity.existsUnique_subspacePoly`), and over an algebraically closed field the condition on the degree can be dropped (`Singularity.existsUnique_subspacePoly_of_isAlgClosed`).
* Conversely the roots in `F` of a nonzero `p`-polynomial `A` form a finite additive subgroup, the kernel of `x ↦ A(x)` (`Singularity.IsPPolynomial.evalAddHom`), with at most `deg A` elements, and with exactly `deg A` elements when `A` is separable and splits. Then `A = a_n P_W` for this kernel `W` (`Singularity.IsPPolynomial.eq_C_mul_subspacePoly`). Every subgroup of a field of characteristic `p` is an `𝔽_p`-subspace, so these are the finite `𝔽_p`-subspaces of Theorem 5.4.2.
* Over an algebraically closed field a nonzero `p`-polynomial is surjective, and its fibres are the cosets of its kernel (`Singularity.IsPPolynomial.surjective_eval`, `Singularity.IsPPolynomial.eval_eq_eval_iff`).
* The absolute values of the roots, for any valuation `v` on `F`. The coefficient of `T` in `P_W` is `∏_{w ≠ 0} (-w)`, so `v(a_1) = ∏_{w ∈ W, w ≠ 0} v(w)` (`Singularity.valuation_coeff_one_subspacePoly`). Outside the disc spanned by `W`, `v(P_W(x)) = v(x)^{|W|}`, and inside the disc of the smallest nonzero root, `v(P_W(x)) = v(a_1) v(x)` (`Singularity.valuation_eval_subspacePoly_of_lt`, `Singularity.valuation_eval_subspacePoly_of_gt`). For a general `p`-polynomial `A = ∑_i a_i T^{p^i}` the absolute value of a nonzero root `x` is a break radius: two of the terms `v(a_i) v(x)^{p^i}` attain their maximum (`Singularity.IsPPolynomial.exists_valuation_eq_of_eval_eq_zero`), as the remark after Theorem 5.4.4 says.
-/

open Polynomial

namespace Singularity

section Subspace

variable {F : Type*} [Field F] (W : AddSubgroup F) [Fintype W]

/-- The polynomial `P_W = ∏_{w ∈ W} (T - w)` of a finite additive subgroup `W` of a field, as in Theorem 5.4.2(c) of Volume 10. -/
noncomputable def subspacePoly : F[X] :=
  ∏ w : W, (X - C (w : F))

/-- `P_W` is monic. -/
theorem subspacePoly_monic : (subspacePoly W).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

/-- `P_W` has degree `|W|`. -/
theorem natDegree_subspacePoly : (subspacePoly W).natDegree = Fintype.card W := by
  rw [subspacePoly, natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
  simp

/-- `P_W` is not zero. -/
theorem subspacePoly_ne_zero : subspacePoly W ≠ 0 :=
  (subspacePoly_monic W).ne_zero

/-- The value of `P_W` at `x` is `∏_{w ∈ W} (x - w)`. -/
theorem eval_subspacePoly (x : F) : (subspacePoly W).eval x = ∏ w : W, (x - (w : F)) := by
  simp [subspacePoly, eval_prod]

/-- The roots of `P_W` in `F` are exactly the elements of `W`. -/
theorem eval_subspacePoly_eq_zero_iff {x : F} : (subspacePoly W).eval x = 0 ↔ x ∈ W := by
  rw [eval_subspacePoly, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨w, -, hw⟩
    rw [sub_eq_zero.1 hw]
    exact w.2
  · intro hx
    exact ⟨⟨x, hx⟩, Finset.mem_univ _, sub_self x⟩

/-- `P_W` is separable, since its `|W|` roots are distinct. -/
theorem separable_subspacePoly : (subspacePoly W).Separable :=
  separable_prod_X_sub_C W

/-- The uniqueness in Theorem 5.4.2 of Volume 10: a monic polynomial of degree `|W|` that vanishes on `W` is `P_W`. The difference has degree less than `|W|` and vanishes at the `|W|` points of `W`. -/
theorem eq_subspacePoly {A : F[X]} (hA : A.Monic) (hdeg : A.natDegree = Fintype.card W)
    (hW : ∀ w ∈ W, A.eval w = 0) : A = subspacePoly W := by
  have hP := subspacePoly_monic W
  refine eq_of_degree_sub_lt_of_eval_finset_eq
    (s := Finset.univ.map (Function.Embedding.subtype (· ∈ W))) ?_ ?_
  · have hd : A.degree = (subspacePoly W).degree := by
      rw [degree_eq_natDegree hA.ne_zero, degree_eq_natDegree hP.ne_zero, hdeg,
        natDegree_subspacePoly]
    have h := degree_sub_lt_left hd hA.ne_zero (by rw [hA.leadingCoeff, hP.leadingCoeff])
    rwa [degree_eq_natDegree hA.ne_zero, hdeg, ← Finset.card_univ,
      ← Finset.card_map (Function.Embedding.subtype (· ∈ W))] at h
  · intro x hx
    obtain ⟨w, -, rfl⟩ := Finset.mem_map.1 hx
    change A.eval (w : F) = (subspacePoly W).eval (w : F)
    rw [hW w w.2, (eval_subspacePoly_eq_zero_iff W).2 w.2]

/-- The coefficient of `T` in `P_W` is the product of the `-w` over the nonzero `w ∈ W`. -/
theorem coeff_one_subspacePoly [DecidableEq F] :
    (subspacePoly W).coeff 1 = ∏ w ∈ Finset.univ.erase (0 : W), -(w : F) := by
  rw [subspacePoly, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : W))]
  simp only [ZeroMemClass.coe_zero, map_zero, sub_zero]
  rw [show (1 : ℕ) = 0 + 1 from rfl, coeff_X_mul, coeff_zero_eq_eval_zero, eval_prod]
  simp

/-- The coefficient of `T` in `P_W` is not zero. -/
theorem coeff_one_subspacePoly_ne_zero : (subspacePoly W).coeff 1 ≠ 0 := by
  classical
  rw [coeff_one_subspacePoly]
  exact Finset.prod_ne_zero_iff.2 fun w hw =>
    neg_ne_zero.2 fun h => (Finset.mem_erase.1 hw).1 (Subtype.ext h)

variable (p : ℕ) [hp : Fact p.Prime] [CharP F p]

/-- Theorem 5.4.2(c) of Volume 10: in characteristic `p`, `P_W` is a `p`-polynomial. -/
theorem isPPolynomial_subspacePoly : IsPPolynomial p (subspacePoly W) :=
  (isPPolynomial_prod_X_sub_C p W).1

/-- In characteristic `p`, `|W|` is a power of `p`. -/
theorem exists_card_eq_pow : ∃ n, Fintype.card W = p ^ n :=
  (isPPolynomial_prod_X_sub_C p W).2

/-- Theorem 5.4.2(c) of Volume 10 with uniqueness: a finite additive subgroup `W` of a field of characteristic `p`, an `𝔽_p`-subspace, is the set of roots in `F` of exactly one monic separable additive polynomial of degree `|W|`, namely `P_W`. Without the degree the uniqueness fails over fields that are not algebraically closed: over `𝔽_3` both `T` and `T^3 + T` have the single root `0`. -/
theorem existsUnique_subspacePoly :
    ∃! A : F[X], A.Monic ∧ IsPPolynomial p A ∧ A.Separable ∧ A.natDegree = Fintype.card W ∧
      ∀ x, A.eval x = 0 ↔ x ∈ W :=
  ⟨subspacePoly W, ⟨subspacePoly_monic W, isPPolynomial_subspacePoly W p, separable_subspacePoly W,
    natDegree_subspacePoly W, fun _ => eval_subspacePoly_eq_zero_iff W⟩,
    fun _ ⟨hA, _, _, hdeg, hroot⟩ => eq_subspacePoly W hA hdeg fun w hw => (hroot w).2 hw⟩

end Subspace

section RootSubgroup

variable {F : Type*} [Field F] (p : ℕ) [hp : Fact p.Prime] [CharP F p] {A : F[X]}

/-- A `p`-polynomial `A` as an additive map `x ↦ A(x)`. Its kernel is the group of roots of `A` in `F`, an `𝔽_p`-subspace. -/
noncomputable def IsPPolynomial.evalAddHom (hA : IsPPolynomial p A) : F →+ F :=
  AddMonoidHom.mk' (fun x => A.eval x) (eval_add_of_coeff_ne_zero hA)

@[simp]
theorem IsPPolynomial.evalAddHom_apply (hA : IsPPolynomial p A) (x : F) :
    hA.evalAddHom p x = A.eval x :=
  rfl

/-- The kernel of `x ↦ A(x)` is the set of roots of `A` in `F`. -/
theorem IsPPolynomial.mem_ker_evalAddHom (hA : IsPPolynomial p A) {x : F} :
    x ∈ (hA.evalAddHom p).ker ↔ A.eval x = 0 :=
  AddMonoidHom.mem_ker

/-- Two points have the same value under a `p`-polynomial exactly when their difference is a root. -/
theorem IsPPolynomial.eval_eq_eval_iff (hA : IsPPolynomial p A) {x y : F} :
    A.eval x = A.eval y ↔ x - y ∈ (hA.evalAddHom p).ker := by
  rw [hA.mem_ker_evalAddHom p, eval_sub_of_additive (eval_add_of_coeff_ne_zero hA), sub_eq_zero]

/-- The roots of a nonzero `p`-polynomial in `F`, counted without multiplicity, are the roots of the multiset `A.roots`. -/
theorem IsPPolynomial.natCard_ker_eq_card_toFinset [DecidableEq F] (hA : IsPPolynomial p A)
    (hA0 : A ≠ 0) : Nat.card (hA.evalAddHom p).ker = A.roots.toFinset.card := by
  rw [← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun x => by
    rw [hA.mem_ker_evalAddHom p, Multiset.mem_toFinset, mem_roots hA0, IsRoot])

/-- The roots of a nonzero `p`-polynomial in `F` form a finite subgroup. -/
theorem IsPPolynomial.finite_ker (hA : IsPPolynomial p A) (hA0 : A ≠ 0) :
    Finite (hA.evalAddHom p).ker := by
  classical
  refine Set.Finite.to_subtype (s := ((hA.evalAddHom p).ker : Set F))
    (A.roots.toFinset.finite_toSet.subset fun x hx => ?_)
  rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hA0, IsRoot]
  exact (hA.mem_ker_evalAddHom p).1 hx

/-- A nonzero `p`-polynomial has at most `deg A` roots in `F`. -/
theorem IsPPolynomial.natCard_ker_le (hA : IsPPolynomial p A) (hA0 : A ≠ 0) :
    Nat.card (hA.evalAddHom p).ker ≤ A.natDegree := by
  classical
  rw [hA.natCard_ker_eq_card_toFinset p hA0]
  exact (Multiset.toFinset_card_le _).trans (card_roots' A)

/-- Theorem 5.4.2(b) of Volume 10 over `F`: a separable `p`-polynomial that splits over `F` has exactly `deg A` roots in `F`. -/
theorem IsPPolynomial.natCard_ker (hA : IsPPolynomial p A) (hsep : A.Separable) (hs : A.Splits) :
    Nat.card (hA.evalAddHom p).ker = A.natDegree := by
  classical
  rw [hA.natCard_ker_eq_card_toFinset p hsep.ne_zero, Multiset.toFinset_card_of_nodup (nodup_roots hsep),
    hs.natDegree_eq_card_roots]

/-- Theorem 5.4.2(b) of Volume 10 over `F`: a separable `p`-polynomial `A` that splits over `F` is `a_n P_W`, where `W` is its group of roots in `F` and `a_n` its leading coefficient. With `Singularity.existsUnique_subspacePoly` this makes `W ↦ P_W` a bijection between the finite subgroups of `F` and the monic separable `p`-polynomials that split over `F`. -/
theorem IsPPolynomial.eq_C_mul_subspacePoly (hA : IsPPolynomial p A) (hsep : A.Separable)
    (hs : A.Splits) [Fintype (hA.evalAddHom p).ker] :
    A = C A.leadingCoeff * subspacePoly (hA.evalAddHom p).ker := by
  have hA0 := hsep.ne_zero
  have hl : A.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hA0
  set M := C A.leadingCoeff⁻¹ * A with hM
  have hMm : M.Monic := monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hl)
  have hMA : A = C A.leadingCoeff * M := by
    rw [hM, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hl, C_1, one_mul]
  have hdeg : M.natDegree = Fintype.card (hA.evalAddHom p).ker := by
    rw [hM, natDegree_C_mul (inv_ne_zero hl), ← Nat.card_eq_fintype_card, hA.natCard_ker p hsep hs]
  have hPM : subspacePoly (hA.evalAddHom p).ker = M :=
    (eq_subspacePoly _ hMm hdeg fun w hw => by
      rw [hM, eval_mul, (hA.mem_ker_evalAddHom p).1 hw, mul_zero]).symm
  rw [hPM]
  exact hMA

omit [CharP F p] in
/-- Over an algebraically closed field a nonzero `p`-polynomial is surjective: `A - c` has positive degree, so it has a root. -/
theorem IsPPolynomial.surjective_eval [IsAlgClosed F] (hA : IsPPolynomial p A) (hA0 : A ≠ 0) :
    Function.Surjective fun x => A.eval x := by
  intro c
  have hdeg : 0 < A.degree := by
    rw [← natDegree_pos_iff_degree_pos, Nat.pos_iff_ne_zero]
    intro h
    exact hA0 (by rw [eq_C_of_natDegree_eq_zero h, hA.coeff_zero p, C_0])
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (A - C c) (by rw [degree_sub_C hdeg]; exact hdeg.ne')
  exact ⟨x, by rwa [IsRoot, eval_sub, eval_C, sub_eq_zero] at hx⟩

/-- Over an algebraically closed field, Theorem 5.4.2(b) and (c) of Volume 10 together: a finite additive subgroup `W` is the set of roots of exactly one monic separable additive polynomial, namely `P_W`. -/
theorem existsUnique_subspacePoly_of_isAlgClosed [IsAlgClosed F] (W : AddSubgroup F) [Fintype W] :
    ∃! A : F[X], A.Monic ∧ IsPPolynomial p A ∧ A.Separable ∧ ∀ x, A.eval x = 0 ↔ x ∈ W := by
  refine ⟨subspacePoly W, ⟨subspacePoly_monic W, isPPolynomial_subspacePoly W p,
    separable_subspacePoly W, fun _ => eval_subspacePoly_eq_zero_iff W⟩, ?_⟩
  rintro A ⟨hA, hAp, hsep, hroot⟩
  refine eq_subspacePoly W hA ?_ fun w hw => (hroot w).2 hw
  have hk : (hAp.evalAddHom p).ker = W := by
    ext x
    rw [hAp.mem_ker_evalAddHom p, hroot]
  rw [← hAp.natCard_ker p hsep (IsAlgClosed.splits A), hk, Nat.card_eq_fintype_card]

end RootSubgroup

section Valuation

variable {F : Type*} [Field F] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀)

/-- The absolute values of the roots of `P_W`: the absolute value of the coefficient `a_1` of `T` is the product of the absolute values of the nonzero `w ∈ W`. -/
theorem valuation_coeff_one_subspacePoly [DecidableEq F] (W : AddSubgroup F) [Fintype W] :
    v ((subspacePoly W).coeff 1) = ∏ w ∈ Finset.univ.erase (0 : W), v (w : F) := by
  rw [coeff_one_subspacePoly, map_prod]
  simp

/-- Outside the disc spanned by `W` the polynomial `P_W` behaves like `T^{|W|}`: if `v(w) < v(x)` for all `w ∈ W`, then `v(P_W(x)) = v(x)^{|W|}`. -/
theorem valuation_eval_subspacePoly_of_lt (W : AddSubgroup F) [Fintype W] {x : F}
    (hx : ∀ w ∈ W, v w < v x) : v ((subspacePoly W).eval x) = v x ^ Fintype.card W := by
  rw [eval_subspacePoly, map_prod,
    Finset.prod_congr rfl fun (w : W) _ => v.map_sub_eq_of_lt_left (hx (w : F) w.2),
    Finset.prod_const, Finset.card_univ]

/-- Inside the disc of the smallest nonzero root, `P_W` behaves like its linear term: if `v(x) < v(w)` for all nonzero `w ∈ W`, then `v(P_W(x)) = v(a_1) v(x)`. -/
theorem valuation_eval_subspacePoly_of_gt [DecidableEq F] (W : AddSubgroup F) [Fintype W] {x : F}
    (hx : ∀ w ∈ W, w ≠ 0 → v x < v w) :
    v ((subspacePoly W).eval x) = v ((subspacePoly W).coeff 1) * v x := by
  rw [eval_subspacePoly, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : W)),
    valuation_coeff_one_subspacePoly, map_mul, map_prod, ZeroMemClass.coe_zero, sub_zero, mul_comm (v x)]
  congr 1
  refine Finset.prod_congr rfl fun w hw => v.map_sub_eq_of_lt_right (hx w w.2 ?_)
  intro h
  exact (Finset.mem_erase.1 hw).1 (Subtype.ext h)

/-- The absolute value of a nonzero root `x` of a nonzero polynomial `A = ∑_n a_n T^n` is a break radius of its Newton polygon: the largest of the terms `v(a_n x^n)` is attained by two different indices. Otherwise the largest term would dominate the sum, which is `A(x) = 0`. -/
theorem exists_valuation_coeff_mul_pow_eq {A : F[X]} (hA0 : A ≠ 0) {x : F} (hx0 : x ≠ 0)
    (hroot : A.eval x = 0) :
    ∃ i j, i ≠ j ∧ A.coeff i ≠ 0 ∧ A.coeff j ≠ 0 ∧ v (A.coeff i * x ^ i) = v (A.coeff j * x ^ j) ∧
      ∀ n, v (A.coeff n * x ^ n) ≤ v (A.coeff i * x ^ i) := by
  classical
  obtain ⟨i, hi, hmax⟩ := A.support.exists_max_image (fun n => v (A.coeff n * x ^ n))
    (nonempty_support_iff.2 hA0)
  have hmax' : ∀ n, v (A.coeff n * x ^ n) ≤ v (A.coeff i * x ^ i) := by
    intro n
    by_cases hn : n ∈ A.support
    · exact hmax n hn
    · rw [notMem_support_iff.1 hn, zero_mul, map_zero]
      exact zero_le
  by_contra hcon
  have hlt : ∀ j ∈ A.support \ {i}, v (A.coeff j * x ^ j) < v (A.coeff i * x ^ i) := by
    intro j hj
    obtain ⟨hj, hji⟩ := Finset.mem_sdiff.1 hj
    have hji : j ≠ i := fun h => hji (Finset.mem_singleton.2 h)
    refine lt_of_le_of_ne (hmax' j) fun h => ?_
    exact hcon ⟨i, j, hji.symm, mem_support_iff.1 hi, mem_support_iff.1 hj, h.symm, hmax'⟩
  have hsum : A.eval x = ∑ j ∈ A.support, A.coeff j * x ^ j := by
    rw [eval_eq_sum, Polynomial.sum_def]
  have hv := v.map_sum_eq_of_lt hi hlt
  rw [← hsum, hroot, map_zero] at hv
  exact (v.ne_zero_iff.2 (mul_ne_zero (mem_support_iff.1 hi) (pow_ne_zero _ hx0))) hv.symm

variable (p : ℕ)

/-- The absolute values of the roots of a `p`-polynomial, the remark after Theorem 5.4.4 of Volume 10. Let `A = ∑_i a_i T^{p^i}` be a nonzero `p`-polynomial and `x ≠ 0` a root of `A`. Then two of the terms `v(a_i) v(x)^{p^i}`, for indices `i < j`, are equal and maximal among all terms: `v(x)` is a radius at which the Newton polygon of `A` breaks. -/
theorem IsPPolynomial.exists_valuation_eq_of_eval_eq_zero {A : F[X]} (hA : IsPPolynomial p A)
    (hA0 : A ≠ 0) {x : F} (hx0 : x ≠ 0) (hroot : A.eval x = 0) :
    ∃ i j, i < j ∧ A.coeff (p ^ i) ≠ 0 ∧ A.coeff (p ^ j) ≠ 0 ∧
      v (A.coeff (p ^ i)) * v x ^ p ^ i = v (A.coeff (p ^ j)) * v x ^ p ^ j ∧
      ∀ m, v (A.coeff (p ^ m)) * v x ^ p ^ m ≤ v (A.coeff (p ^ i)) * v x ^ p ^ i := by
  obtain ⟨n₁, n₂, hne, h₁, h₂, heq, hmax⟩ := exists_valuation_coeff_mul_pow_eq v hA0 hx0 hroot
  obtain ⟨a, rfl⟩ := hA n₁ h₁
  obtain ⟨b, rfl⟩ := hA n₂ h₂
  simp only [map_mul, map_pow] at heq hmax
  have hab : a ≠ b := fun h => hne (by rw [h])
  rcases lt_or_gt_of_ne hab with h | h
  · exact ⟨a, b, h, h₁, h₂, heq, fun m => hmax _⟩
  · exact ⟨b, a, h, h₂, h₁, heq.symm, fun m => heq ▸ hmax _⟩

end Valuation

end Singularity
