/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Statements.PrincipalizationQP
import Singularity.Surface.Blowup.Exceptional
import Singularity.Valuation.T8KernelOneCrit

/-!
# Case (S) of the kernel K1 and the test case of product type

This file is a part of the Lean work on Target T8 of milestone S16 (issue #686). It states Items 5 and 6 of Section 11 of the research note on Core S of the kernel K1 (small multiplicities), in the form that the referee report on that note (Sections 9 and 13) approves, and it proves the reduction of Item 6 to Item 5.

The coordinates of `A^4_k` are `x, y, w, z`, that is `X 0, X 1, X 2, X 3` in `MvPolynomial (Fin 4) k`. The test case of Example 12.16.13 of the handbook is the ideal `I = (z^p + g, x^a y^b)` with `a, b ≥ 1`. Corollary 12.16.43, part 1 (Corollary 5.1, part 1, of the note) says: if `g = g_0(y, w)` and each critical point of `g_0` lies on the line `{y = 0}`, then the kernel K1 holds for `(A^4_k, I)`. Example 12.16.44 (Example 5.2 of the note) applies this to `g_0 = (w^2 - y^3)^2 + w^5` in characteristic `p ≥ 7`. This is case (S) of the target.

## Main definitions and results

* `affineFourStructureMap k`: the structure morphism `A^4_k ⟶ Spec k`.
* `caseSPoly k`: the polynomial `g_0 = (w^2 - y^3)^2 + w^5` in `k[y, w]`, with `y = X 0` and `w = X 1`.
* `WeakPrincipalizationTestCaseProduct k p`: Item 5 of the note, Corollary 12.16.43, part 1, over an algebraically closed field. Statement only.
* `WeakPrincipalizationCaseS k p a b`: Item 6 of the note, Example 12.16.44, part 1, the kernel K1 for case (S). Statement only.
* `weakPrincipalizationCaseS_of_testCaseProduct`: in characteristic `p ≥ 7`, Item 5 gives Item 6 for all `a, b ≥ 1`. The proof uses the critical points of `g_0` (`T8KernelOneCrit.g0_crit_y_eq_zero` and `T8KernelOneCrit.pderiv_g0`).

## The choices

The two statements are definitions of propositions. The library does not prove them, and it does not assume them. The handbook proves Corollary 12.16.43 with Theorem 12.16.40, which uses the theorem of Cossart, Jannsen and Saito [CJS20, Theorem 0.3] and Proposition 12.16.10. Mathlib has no blowups, so this proof is not formal. `WeakPrincipalizationTestCaseProduct k p` is a special case of the kernel K1 (`WeakPrincipalizationFourQP k`): it is the same conclusion for one pair `(U, I)`, with `U = A^4_k`.

As the referee report asks:

* The ideal sheaf of an ideal `J` of `k[x, y, w, z]` on `A^4_k` is `Singularity.Algebra.specIdealSheaf J`. The note has a placeholder name here.
* The statements have the hypothesis `[Fact p.Prime]`. It is not necessary for the truth: for a field, `CharP k p` gives that `p` is prime or `p = 0`.
* The statements have no `let` binders under `∀`. The ideals are explicit terms.
* The map `rename ![(1 : Fin 4), 2]` sends `y = X 0` to `X 1` and `w = X 1` to `X 2`.

The hypothesis on the critical points is on the `k`-points, and this is sufficient because `k` is algebraically closed. If `g_0` is a `p`-th power, both partial derivatives are zero, and the hypothesis fails at `y = 1`. So this case is excluded. Example 12.16.13 settles it.

## References

* The research note on Core S of the kernel K1, Corollary 5.1, Example 5.2 and Section 11, Items 5 and 6.
* The referee report on that note, Sections 9 and 13.
* The handbook, Volume 9, Example 12.16.13, Theorem 12.16.40, Corollary 12.16.43 and Example 12.16.44.
* [CJS20] V. Cossart, U. Jannsen and S. Saito, *Desingularization: invariants and strategy*, Lecture Notes in Mathematics 2270, Springer, 2020, Theorem 0.3.
-/

open AlgebraicGeometry CategoryTheory MvPolynomial

universe u

namespace Singularity.T8KernelOneCaseS

variable (k : Type u) [Field k]

/-- The structure morphism `A^4_k ⟶ Spec k` of the affine space `A^4_k = Spec k[x, y, w, z]`. -/
noncomputable def affineFourStructureMap :
    Spec (.of (MvPolynomial (Fin 4) k)) ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin 4) k)))

/-- The polynomial `g_0 = (w^2 - y^3)^2 + w^5` of case (S) (Example 5.2 of the note), in `k[y, w]` with `y = X 0` and `w = X 1`. -/
noncomputable def caseSPoly : MvPolynomial (Fin 2) k :=
  (X 1 ^ 2 - X 0 ^ 3) ^ 2 + X 1 ^ 5

/-- **Item 5 of the note: the kernel K1 for the test case of product type (Corollary 12.16.43, part 1), statement only.** Let `k` be an algebraically closed field of characteristic `p`, let `g_0 ∈ k[y, w]` and let `a, b ≥ 1`. Assume that each common zero `(y, w)` in `k^2` of the two partial derivatives of `g_0` has `y = 0`. Let `F = z^p + g_0(y, w)` and `I = (F, x^a y^b)` on `A^4_k` with the coordinates `x, y, w, z`. Then `I` has a weak principalization `σ : W ⟶ A^4_k` (`IsWeakPrincipalization`) with `W` quasi-projective over `k`.

This is a special case of the kernel K1 (`WeakPrincipalizationFourQP k`), for one pair `(U, I)`. The handbook proves it with Theorem 12.16.40, given the theorem of Cossart, Jannsen and Saito [CJS20, Theorem 0.3]. The library does not prove it. -/
def WeakPrincipalizationTestCaseProduct (k : Type u) [Field k] [IsAlgClosed k] (p : ℕ)
    [Fact p.Prime] [CharP k p] : Prop :=
  ∀ (g0 : MvPolynomial (Fin 2) k) (a b : ℕ), 1 ≤ a → 1 ≤ b →
    (∀ y w : k, eval ![y, w] (pderiv 0 g0) = 0 → eval ![y, w] (pderiv 1 g0) = 0 → y = 0) →
    ∃ (W : Scheme.{u}) (σ : W ⟶ Spec (.of (MvPolynomial (Fin 4) k))),
      IsWeakPrincipalization (Singularity.Algebra.specIdealSheaf
        (Ideal.span {X 3 ^ p + rename ![(1 : Fin 4), 2] g0, X 0 ^ a * X 1 ^ b})) σ ∧
      IsQuasiProjectiveOver k W (σ ≫ affineFourStructureMap k)

/-- **Item 6 of the note: the kernel K1 for case (S) (Example 12.16.44, part 1), statement only.** Let `k` be an algebraically closed field of characteristic `p`, and let `a, b ≥ 1`. Let `F = z^p + (w^2 - y^3)^2 + w^5` and `I = (F, x^a y^b)` on `A^4_k` with the coordinates `x, y, w, z`. Then `I` has a weak principalization `σ : W ⟶ A^4_k` (`IsWeakPrincipalization`) with `W` quasi-projective over `k`.

For `p ≥ 7` this follows from `WeakPrincipalizationTestCaseProduct k p` (`weakPrincipalizationCaseS_of_testCaseProduct`). The handbook proves it with Theorem 12.16.40, given the theorem of Cossart, Jannsen and Saito [CJS20, Theorem 0.3]. The library does not prove it. -/
def WeakPrincipalizationCaseS (k : Type u) [Field k] [IsAlgClosed k] (p a b : ℕ)
    [Fact p.Prime] [CharP k p] : Prop :=
  ∃ (W : Scheme.{u}) (σ : W ⟶ Spec (.of (MvPolynomial (Fin 4) k))),
    IsWeakPrincipalization (Singularity.Algebra.specIdealSheaf
      (Ideal.span {X 3 ^ p + (X 2 ^ 2 - X 1 ^ 3) ^ 2 + X 2 ^ 5, X 0 ^ a * X 1 ^ b})) σ ∧
    IsQuasiProjectiveOver k W (σ ≫ affineFourStructureMap k)

/-- The map `y ↦ X 1`, `w ↦ X 2` sends `g_0 = (w^2 - y^3)^2 + w^5` to `(X 2^2 - X 1^3)^2 + X 2^5`. -/
theorem rename_caseSPoly :
    rename ![(1 : Fin 4), 2] (caseSPoly k) = (X 2 ^ 2 - X 1 ^ 3) ^ 2 + X 2 ^ 5 := by
  simp [caseSPoly, rename_X]

/-- **Example 12.16.30, part 1, in the form of Item 1 of the note.** Let `k` be a field of characteristic `p ≥ 7`. Each common zero `(y, w)` in `k^2` of the two partial derivatives of `g_0 = (w^2 - y^3)^2 + w^5` has `y = 0`. -/
theorem caseSPoly_crit_y_eq_zero (p : ℕ) [Fact p.Prime] [CharP k p] (hp : 7 ≤ p) (y w : k)
    (h0 : eval ![y, w] (pderiv 0 (caseSPoly k)) = 0)
    (h1 : eval ![y, w] (pderiv 1 (caseSPoly k)) = 0) : y = 0 := by
  obtain ⟨d1, d0⟩ := T8KernelOneCrit.pderiv_g0 k
  rw [caseSPoly, d0] at h0
  rw [caseSPoly, d1] at h1
  simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat, eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  exact T8KernelOneCrit.g0_crit_y_eq_zero p hp h0 h1

/-- **Item 6 of the note from Item 5.** Let `k` be an algebraically closed field of characteristic `p ≥ 7`. If the kernel K1 holds for the test case of product type (`WeakPrincipalizationTestCaseProduct k p`), then it holds for case (S) (`WeakPrincipalizationCaseS k p a b`) for all `a, b ≥ 1`.

Proof: apply the hypothesis to `g_0 = (w^2 - y^3)^2 + w^5`. The critical points of `g_0` lie on `{y = 0}` (`caseSPoly_crit_y_eq_zero`), and `z^p + g_0(y, w)` is the polynomial `F` of case (S) (`rename_caseSPoly`). The hypothesis is an argument of the theorem. It is not an axiom. -/
theorem weakPrincipalizationCaseS_of_testCaseProduct (k : Type u) [Field k] [IsAlgClosed k]
    (p : ℕ) [Fact p.Prime] [CharP k p] (hp : 7 ≤ p)
    (h : WeakPrincipalizationTestCaseProduct k p) (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    WeakPrincipalizationCaseS k p a b := by
  have h' := h (caseSPoly k) a b ha hb (caseSPoly_crit_y_eq_zero k p hp)
  rw [rename_caseSPoly, ← add_assoc] at h'
  exact h'

end Singularity.T8KernelOneCaseS
