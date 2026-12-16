/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.PushClauses
import Singularity.Charts.Proof.MonicQuotientBasis

/-!
# The twist quotient

The twist system of a coefficient family `c` over a commutative ring `R` is homogenized by a scale `ν`: the `i`-th polynomial is `Σ_j Σ_d c i j d · ν^(p^D - p^d) · Y_j^(p^d)`, where `Y_j` is a pivoted variable `X_l` for `j = inr l` and a parameter, a variable of the base ring `R[X]`, for `j = inl l`. At `ν = 1` and along a ring hom into `Ω` it evaluates to the twist polynomial `twistPoly`. When the `inr` block at the top `p`-degree `D` is the identity and `1 < p`, the `i`-th polynomial is `X_i^(p^D)` plus terms of total degree `< p^D` in the pivoted variables, so the quotient by the system is free over `R[X]` with basis the standard monomials.

## Main definitions

* `Letter.pivVar`: the variables of the twist system, parameters in the base and pivoted variables.
* `Letter.homTwistPoly p c ν i`: the `i`-th homogenized twist polynomial.
* `Letter.TwistQuot p c ν`: the quotient by the homogenized twist system.
* `Letter.twistQuotBasis`: the basis of standard monomials of the twist quotient over `R[X]`.

## Main statements

* `Letter.eval₂_homTwistPoly`, `Letter.eval₂_homTwistPoly_one`: the values of the system along a ring hom.
* `Letter.twistQuotBasis_apply`, `Letter.twistQuot_free`, `Letter.twistQuot_finite`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPolynomial

universe u

namespace Singularity.Charts.Letter

variable {κ : Type*} [Field κ] {R : Type u} [CommRing R] {e D : ℕ}

/-- The variables of the twist system: the parameter `X_l` of the base ring for `inl l`, and the
pivoted variable `X_l` for `inr l`. -/
noncomputable def pivVar {R : Type u} [CommRing R] {e : ℕ} :
    Fin e ⊕ Fin e → MvPolynomial (Fin e) (MvPolynomial (Fin e) R) :=
  Sum.elim (fun l => C (X l)) X

/-- The `i`-th twist polynomial homogenized by `ν`: `Σ_j Σ_d c i j d · ν^(p^D - p^d) · Y_j^(p^d)`. -/
noncomputable def homTwistPoly (p : ℕ) {R : Type u} [CommRing R] {e D : ℕ}
    (c : Fin e → Fin e ⊕ Fin e → Fin (D + 1) → R) (ν : R) (i : Fin e) :
    MvPolynomial (Fin e) (MvPolynomial (Fin e) R) :=
  ∑ j, ∑ d, C (C (c i j d * ν ^ (p ^ D - p ^ (d : ℕ)))) * pivVar j ^ p ^ (d : ℕ)

/-- The quotient by the homogenized twist system, an algebra over `R[X]`. -/
abbrev TwistQuot (p : ℕ) {R : Type u} [CommRing R] {e D : ℕ}
    (c : Fin e → Fin e ⊕ Fin e → Fin (D + 1) → R) (ν : R) :=
  MvPolynomial (Fin e) (MvPolynomial (Fin e) R) ⧸ Ideal.span (Set.range (homTwistPoly p c ν))

variable {p : ℕ} {c : Fin e → Fin e ⊕ Fin e → Fin (D + 1) → R} {ν : R}

private lemma eval₂_pivVar (φ : R →+* HahnSeries ℝ κ) (z : Fin e ⊕ Fin e → HahnSeries ℝ κ)
    (j : Fin e ⊕ Fin e) : eval₂ (eval₂Hom φ (z ∘ Sum.inl)) (z ∘ Sum.inr) (pivVar j) = z j := by
  cases j <;> simp [pivVar]

theorem eval₂_homTwistPoly (φ : R →+* HahnSeries ℝ κ) (z : Fin e ⊕ Fin e → HahnSeries ℝ κ)
    (i : Fin e) : eval₂ (eval₂Hom φ (z ∘ Sum.inl)) (z ∘ Sum.inr) (homTwistPoly p c ν i) =
      ∑ j, ∑ d, φ (c i j d) * φ ν ^ (p ^ D - p ^ (d : ℕ)) * z j ^ p ^ (d : ℕ) := by
  simp [homTwistPoly, eval₂_sum, eval₂_pivVar]

theorem eval₂_homTwistPoly_one (φ : R →+* HahnSeries ℝ κ) (z : Fin e ⊕ Fin e → HahnSeries ℝ κ)
    (i : Fin e) : eval₂ (eval₂Hom φ (z ∘ Sum.inl)) (z ∘ Sum.inr) (homTwistPoly p c 1 i) =
      eval z (twistPoly p (fun i j d => φ (c i j d)) i) := by
  simp [eval₂_homTwistPoly, twistPoly]

private lemma totalDegree_sum_lt {ι : Type*} (s : Finset ι)
    (g : ι → MvPolynomial (Fin e) (MvPolynomial (Fin e) R)) {n : ℕ} (hn : 0 < n)
    (h : ∀ i ∈ s, (g i).totalDegree < n) : (∑ i ∈ s, g i).totalDegree < n :=
  (totalDegree_finsetSum s g).trans_lt ((Finset.sup_lt_iff hn).mpr h)

private lemma totalDegree_homTwistPoly_sub_lt (hp : 1 < p)
    (htop : ∀ i j, c i (Sum.inr j) (Fin.last D) = if i = j then 1 else 0) (i : Fin e) :
    (homTwistPoly p c ν i - X i ^ p ^ D).totalDegree < p ^ D := by
  have hq : 0 < p ^ D := pow_pos (by omega) D
  have htopsum : ∑ l, C (C (c i (Sum.inr l) (Fin.last D) * ν ^ (p ^ D - p ^ D))) *
      (X l : MvPolynomial (Fin e) (MvPolynomial (Fin e) R)) ^ p ^ D = X i ^ p ^ D := by
    rw [Finset.sum_eq_single i (fun l _ hl => by simp [htop, Ne.symm hl]) (by simp)]
    simp [htop]
  have hsplit : homTwistPoly p c ν i - X i ^ p ^ D =
      (∑ l, ∑ d, C (C (c i (Sum.inl l) d * ν ^ (p ^ D - p ^ (d : ℕ)))) * C (X l) ^ p ^ (d : ℕ)) +
      ∑ l, ∑ d : Fin D, C (C (c i (Sum.inr l) d.castSucc * ν ^ (p ^ D - p ^ (d : ℕ)))) *
        X l ^ p ^ (d : ℕ) := by
    rw [← htopsum, homTwistPoly, Fintype.sum_sum_type]
    simp only [pivVar, Sum.elim_inl, Sum.elim_inr, Fin.sum_univ_castSucc, Finset.sum_add_distrib,
      Fin.val_castSucc, Fin.val_last]
    ring
  rw [hsplit]
  refine (totalDegree_add _ _).trans_lt (max_lt ?_ ?_) <;>
    refine totalDegree_sum_lt _ _ hq fun l _ => totalDegree_sum_lt _ _ hq fun d _ => ?_ <;>
    refine (totalDegree_mul _ _).trans_lt ?_ <;> rw [totalDegree_C, zero_add]
  · exact (totalDegree_pow _ _).trans_lt (by rw [totalDegree_C, mul_zero]; exact hq)
  · refine (totalDegree_pow _ _).trans_lt ?_
    have h1 : (X l : MvPolynomial (Fin e) (MvPolynomial (Fin e) R)).totalDegree ≤ 1 := by
      rw [show (X l : MvPolynomial (Fin e) (MvPolynomial (Fin e) R)) = monomial (Finsupp.single l 1) 1
        from rfl]
      exact (totalDegree_monomial_le _ _).trans (by simp)
    calc p ^ (d : ℕ) * (X l : MvPolynomial (Fin e) (MvPolynomial (Fin e) R)).totalDegree
        ≤ p ^ (d : ℕ) := by simpa using Nat.mul_le_mul_left (p ^ (d : ℕ)) h1
      _ < p ^ D := Nat.pow_lt_pow_right hp d.isLt

/-- The basis of standard monomials of the twist quotient over `R[X]`, when `1 < p` and the `inr`
block at the top `p`-degree `D` is the identity. -/
noncomputable def twistQuotBasis (hp : 1 < p)
    (htop : ∀ i j, c i (Sum.inr j) (Fin.last D) = if i = j then 1 else 0) :
    Module.Basis (Fin e → Fin (p ^ D)) (MvPolynomial (Fin e) R) (TwistQuot p c ν) :=
  monicQuotientBasis _ (totalDegree_homTwistPoly_sub_lt hp htop)

theorem twistQuotBasis_apply (hp : 1 < p)
    (htop : ∀ i j, c i (Sum.inr j) (Fin.last D) = if i = j then 1 else 0) (α : Fin e → Fin (p ^ D)) :
    twistQuotBasis (ν := ν) hp htop α =
      Ideal.Quotient.mk _ (monomial (Finsupp.equivFunOnFinite.symm fun i => (α i : ℕ))
        (1 : MvPolynomial (Fin e) R)) :=
  monicQuotientBasis_apply _ _ α

/-- The twist quotient is a free `R[X]`-module. -/
theorem twistQuot_free (hp : 1 < p)
    (htop : ∀ i j, c i (Sum.inr j) (Fin.last D) = if i = j then 1 else 0) :
    Module.Free (MvPolynomial (Fin e) R) (TwistQuot p c ν) :=
  Module.Free.of_basis (twistQuotBasis hp htop)

/-- The twist quotient is a finite `R[X]`-module. -/
theorem twistQuot_finite (hp : 1 < p)
    (htop : ∀ i j, c i (Sum.inr j) (Fin.last D) = if i = j then 1 else 0) :
    Module.Finite (MvPolynomial (Fin e) R) (TwistQuot p c ν) :=
  Module.Finite.of_basis (twistQuotBasis hp htop)

end Singularity.Charts.Letter
