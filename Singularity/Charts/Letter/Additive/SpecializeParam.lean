/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.Additive.ClosureMembership

/-!
# Specializing a parametrization through a parameter

Statement C, issue #1435 (R1 block B3.3). A parametrization `h α (P t) = valueWord h 1 β (Q t)`
whose tuples and coefficients come from a ring `R` through a map `ψ : R →+* κ` holds at a
parameter `t` that is a root of no nonzero polynomial over `R`. Then every polynomial relation
over `L` at the point of the word is a polynomial in `t` over `R` that vanishes, so it is zero,
and it stays zero after any other map `φ : R →+* κ` over `L`. The specialization property of a
word family then moves the parametrization to `φ`, at every parameter.

* `aeval_eval₂_eq_zero_of_eval₂_injective`: a polynomial over `L` vanishing at a point whose
  coordinates are polynomials over `R` evaluated through `ψ` at such a `t` vanishes at the point
  evaluated through `φ` at every `t'`.
* `additivePolyEval_map_eq_eval₂`: the p-polynomial of `g.map ψ` is the polynomial
  `∑ gₙ X ^ p ^ n` over `R`, evaluated through `ψ`.
* `eval₂_subtype_eq_zero_of_notMem`: a point outside a flat containing a subring `R` is a root of
  no nonzero polynomial over `R`.
* `valueWord_cons_rev`: the word with exponents `1, -1, ..., -1` at `α` followed by the tuples of
  `β` in reverse order is `h α s` times the inverse of the value word at `β`.
* `IsWordFamily.param_specialize`: the parametrization moves from `ψ` to `φ`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

namespace Singularity.Charts.Letter

open Set Polynomial

universe u v w w'

section Specialize

variable {L : Type u} {κ : Type v} [Field L] [Field κ] [Algebra L κ] {R : Type w} [CommRing R]

/-- A polynomial over `L` that vanishes at a point whose coordinates are polynomials over `R`,
evaluated through `ψ` at a parameter `t` that is a root of no nonzero polynomial over `R`, vanishes
at the point evaluated through `φ` at every parameter. -/
theorem aeval_eval₂_eq_zero_of_eval₂_injective {ι : Type w'} (lam : L →+* R) {ψ φ : R →+* κ}
    (hψ : ψ.comp lam = algebraMap L κ) (hφ : φ.comp lam = algebraMap L κ) {t : κ}
    (ht : ∀ g : R[X], g.eval₂ ψ t = 0 → g = 0) (v : ι → R[X]) {f : MvPolynomial ι L}
    (hf : MvPolynomial.aeval (fun i => (v i).eval₂ ψ t) f = 0) (t' : κ) :
    MvPolynomial.aeval (fun i => (v i).eval₂ φ t') f = 0 := by
  have key : ∀ χ : R →+* κ, χ.comp lam = algebraMap L κ → ∀ x : κ,
      (MvPolynomial.eval₂ (C.comp lam) v f).eval₂ χ x =
        MvPolynomial.aeval (fun i => (v i).eval₂ χ x) f := by
    intro χ hχ x
    have hc : (eval₂RingHom χ x).comp (C.comp lam) = algebraMap L κ := by
      rw [← hχ]; ext c; simp
    rw [MvPolynomial.aeval_def, ← coe_eval₂RingHom, MvPolynomial.eval₂_comp_left, hc]
    rfl
  rw [← key φ hφ t', ht (MvPolynomial.eval₂ (C.comp lam) v f) (by rw [key ψ hψ t]; exact hf),
    eval₂_zero]

/-- The p-polynomial of `g.map ψ` is the polynomial `∑ gₙ X ^ p ^ n` over `R`, evaluated
through `ψ`. -/
theorem additivePolyEval_map_eq_eval₂ (p : ℕ) (ψ : R →+* κ) (g : R[X]) (x : κ) :
    additivePolyEval p (g.map ψ) x = (g.sum fun n c => monomial (p ^ n) c).eval₂ ψ x := by
  induction g using Polynomial.induction_on' with
  | add a b ha hb =>
    rw [Polynomial.map_add, additivePolyEval_add_left, ha, hb, sum_add_index _ _ _
      (fun _ => monomial_zero_right _) (fun _ _ _ => map_add _ _ _), eval₂_add]
  | monomial n c =>
    rw [map_monomial, additivePolyEval_monomial, sum_monomial_index _ _ (monomial_zero_right _),
      eval₂_monomial]

/-- A point outside a flat that contains a subring `R` is a root of no nonzero polynomial over
`R`. -/
theorem eval₂_subtype_eq_zero_of_notMem {S : Subring κ} {B : Set κ}
    (hB : (AlgebraicIndependent.matroid L κ).IsFlat B) (hS : (S : Set κ) ⊆ B) {t : κ}
    (ht : t ∉ B) (g : S[X]) (hg : g.eval₂ S.subtype t = 0) : g = 0 := by
  by_contra hne
  refine ht (mem_of_eval_eq_zero hB (P := g.map S.subtype)
    ((Polynomial.map_ne_zero_iff S.subtype_injective).2 hne) (fun n => ?_) ?_)
  · rw [coeff_map]
    exact hS (g.coeff n).2
  · rwa [eval_map]

end Specialize

section Word

variable {κ : Type v} {G : Type w} [Group G] {N : ℕ}

/-- The word with exponents `1, -1, ..., -1` at `α` followed by the tuples of `β` in reverse
order is `h α s` times the inverse of the value word at `β`. -/
theorem valueWord_cons_rev (h : (Fin N → κ) → κ → G) {m : ℕ} (a : Fin N → κ) (s : κ)
    (β : Fin m → Fin N → κ) (z : Fin m → κ) :
    valueWord h (Fin.cons 1 fun _ => -1 : Fin (m + 1) → ℤ) (Fin.cons a fun j => β j.rev)
        (Fin.cons s fun j => z j.rev) =
      h a s * (valueWord h (fun _ => 1) β z)⁻¹ := by
  simp only [valueWord, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.prod_cons, zpow_one,
    zpow_neg]
  congr 1
  rw [List.prod_inv_reverse, List.ofFn_eq_map, List.ofFn_eq_map, List.map_map,
    ← List.map_reverse, List.finRange_reverse, List.map_map]
  rfl

end Word

section Param

variable {L : Type u} {κ : Type v} [Field L] [Field κ] [Algebra L κ] {G : Type w} [Group G]
  [MulDistribMulAction (κ ≃ₐ[L] κ) G] {N : ℕ} {u : MvPolynomial (Fin N) L}
  {h : (Fin N → κ) → κ → G}

/-- A parametrization of `h (ψ ∘ a)` by the value word at the tuples `ψ ∘ b l`, with coefficients
from `R`, at a parameter `t` that is a root of no nonzero polynomial over `R`, moves to `φ`: the
parametrization through `φ` holds at every parameter, when `u` does not vanish at the tuples
through `ψ` and through `φ`. -/
theorem IsWordFamily.param_specialize (hu : IsWordFamily L u h) (p : ℕ) {R : Type w'}
    [CommRing R] (lam : L →+* R) {ψ φ : R →+* κ} (hψ : ψ.comp lam = algebraMap L κ)
    (hφ : φ.comp lam = algebraMap L κ) {t : κ} (ht : ∀ g : R[X], g.eval₂ ψ t = 0 → g = 0)
    {e : ℕ} (a : Fin N → R) (b : Fin e → Fin N → R) (P : R[X]) (Q : Fin e → R[X])
    (hua : MvPolynomial.aeval (ψ ∘ a) u ≠ 0) (hub : ∀ l, MvPolynomial.aeval (ψ ∘ b l) u ≠ 0)
    (hua' : MvPolynomial.aeval (φ ∘ a) u ≠ 0) (hub' : ∀ l, MvPolynomial.aeval (φ ∘ b l) u ≠ 0)
    (hPQ : h (ψ ∘ a) (additivePolyEval p (P.map ψ) t) =
      valueWord h (fun _ => 1) (fun l => ψ ∘ b l) fun l => additivePolyEval p ((Q l).map ψ) t)
    (t' : κ) :
    h (φ ∘ a) (additivePolyEval p (P.map φ) t') =
      valueWord h (fun _ => 1) (fun l => φ ∘ b l) fun l => additivePolyEval p ((Q l).map φ) t' := by
  let pp : R[X] → R[X] := fun g => g.sum fun n c => monomial (p ^ n) c
  let v : (Fin (e + 1) × Fin N) ⊕ Fin (e + 1) → R[X] :=
    Sum.elim (fun x => C ((Fin.cons a fun j => b j.rev : Fin (e + 1) → Fin N → R) x.1 x.2))
      (Fin.cons (pp P) fun j => pp (Q j.rev))
  have hv : ∀ (χ : R →+* κ) (x : κ), (fun i => (v i).eval₂ χ x) =
      affinePoint (Fin.cons (χ ∘ a) fun j => (fun l => χ ∘ b l) j.rev)
        (Fin.cons (additivePolyEval p (P.map χ) x) fun j =>
          (fun l => additivePolyEval p ((Q l).map χ) x) j.rev) := by
    intro χ x
    funext i
    rcases i with ⟨j, n⟩ | j
    · induction j using Fin.cases <;> simp [v, affinePoint]
    · induction j using Fin.cases <;> simp [v, pp, affinePoint, additivePolyEval_map_eq_eval₂]
  have hu0 : ∀ χ : R →+* κ, MvPolynomial.aeval (χ ∘ a) u ≠ 0 →
      (∀ l, MvPolynomial.aeval (χ ∘ b l) u ≠ 0) →
      ∀ j, MvPolynomial.aeval ((Fin.cons (χ ∘ a) fun j => (fun l => χ ∘ b l) j.rev :
        Fin (e + 1) → Fin N → κ) j) u ≠ 0 := by
    intro χ h0 h1 j
    induction j using Fin.cases
    · simpa using h0
    · simpa using h1 _
  rw [← mul_inv_eq_one, ← valueWord_cons_rev] at hPQ ⊢
  refine hu.specializes (e + 1) _ _ _ _ _ (hu0 ψ hua hub) (hu0 φ hua' hub') (fun f hf => ?_) hPQ
  rw [← hv] at hf ⊢
  exact aeval_eval₂_eq_zero_of_eval₂_injective lam hψ hφ ht v hf t'

end Param

end Singularity.Charts.Letter
