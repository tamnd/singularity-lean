/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.EtaleIdentity
import Singularity.Flows.Proof.Large.Hahn

/-!
# Hensel roots in `Ω` and the extension of Hensel systems

This file is part II-b (first half) of the patch base of route Θ for Statement C♭ (item Θ3 of Statement C). Existence in Lemma A specializes an element of a patch ring by evaluating a polynomial at a solution of a Hensel system over a point. This file gives the two tools for building such systems: the lemma of Hensel in `Ω`, which gives solutions over every admissible point, and the extension of a Hensel system by new equations, which puts finitely many Hensel roots into one system.

## Main results

* `Charts.exists_root_of_absVal_lt`: the lemma of Hensel in `Ω`. A polynomial `P` over `𝒪` with `|P(a)| < 1` and `|P'(a)| = 1` has a root `ϑ ∈ 𝒪` with `|ϑ - a| ≤ |P(a)|`.
* `Charts.absVal_eval₂_le_one`, `Charts.absVal_eval₂_sub_lt`: a polynomial over a point `φ` with `|φ| ≤ 1` maps the closed unit polydisc into the closed unit ball, and two points at distance `< 1` to two values at distance `< 1`.
* `Charts.ballIdeal`: the ideal `{x ∈ B : |x| < 1}` of a subring `B ≤ 𝒪`. It is prime (`Charts.isPrime_ballIdeal`), the inclusion is admissible for it (`Charts.isAdmissiblePoint_subtype`), and the admissible points for it are the local contractions (`Charts.isAdmissiblePoint_ballIdeal_iff`).
* `Charts.jacobianDet_append`: the Jacobian determinant of a block lower triangular square system is the product of the Jacobian determinants of the diagonal blocks.
* `Charts.HenselSystem.extend`, `Charts.HenselSystem.append`, `Charts.HenselSystem.empty`: a Hensel system extended by new equations in the old and new variables whose Jacobian block in the new variables is a unit modulo `I`; two Hensel systems side by side; the system with no variables.
* `Charts.HenselSystem.isSolution_extend`: the solutions of the extended system are the solutions of the old system together with solutions of the new equations near the new part of the root modulo `I`.
* `Charts.HenselSystem.isSolution_append`: the solutions of two systems side by side are the pairs of solutions.
* `Charts.HenselSystem.exists_isSolution_extend_one`: over an admissible point, a solution of a system extends to a solution of the system extended by one equation in one new variable.

## The proofs

Hensel's lemma: the Newton steps `x ↦ x - P(x) / P'(x)` stay in `𝒪`, keep `|P'(x)| = 1`, and square the residual: `P(x + h) = P(x) + P'(x) h + k h ^ 2` with `k ∈ 𝒪`. The closed balls of radius `c ^ (2 ^ n)`, `c = |P(a)|`, around the Newton points are nested, so spherical completeness of `Ω` gives a common point, and there `|P(ϑ)| ≤ c ^ (2 ^ n)` for all `n`.

The Jacobian matrix of `(G, H)` in the variables `(Y, Z)`, with `G` free of `Z`, is block lower triangular after the reindexing `Fin (m + n) ≃ Fin m ⊕ Fin n`, so its determinant is `J(G) · det (∂H / ∂Z)`.

For one new equation `H(Y, Z)`, a solution `y` over `π` makes `H(y, Z)` a polynomial over `𝒪` in one variable. Its value at `π(z₀)` is close to `π(H(y₀, z₀))`, which is in the open unit ball, and its derivative there is close to `π(∂H / ∂Z (y₀, z₀))`, which is a unit. Hensel's lemma gives the root.
-/

universe u

open MvPolynomial NNReal

namespace Singularity.Charts

variable {κ : Type u} [Field κ]

local notation "Ω" => HahnSeries ℝ κ

local notation "𝒪" => Valuation.integer (absVal (κ := κ))

/-! ### Evaluation bounds -/

section Bounds

variable {A : Type*} [CommRing A] {ι : Type*} {φ : A →+* HahnSeries ℝ κ}

/-- A polynomial over a point `φ` with `|φ| ≤ 1` maps the closed unit polydisc into the closed unit ball. -/
theorem absVal_eval₂_le_one (hφ : ∀ a : A, absVal (κ := κ) (φ a) ≤ 1) {y : ι → Ω} (hy : ∀ i, absVal (y i) ≤ 1)
    (q : MvPolynomial ι A) : absVal (eval₂ φ y q) ≤ 1 := by
  induction q using MvPolynomial.induction_on with
  | C a => rw [eval₂_C]; exact hφ a
  | add p q hp hq => rw [eval₂_add]; exact (Valuation.map_add _ _ _).trans (max_le hp hq)
  | mul_X p i hp =>
    rw [eval₂_mul, eval₂_X, map_mul]
    exact mul_le_one' hp (hy i)

/-- A polynomial over a point `φ` with `|φ| ≤ 1` maps two points of the closed unit polydisc at distance `< 1` to two values at distance `< 1`. -/
theorem absVal_eval₂_sub_lt (hφ : ∀ a : A, absVal (κ := κ) (φ a) ≤ 1) {y y' : ι → Ω}
    (hy : ∀ i, absVal (y i) ≤ 1) (hy' : ∀ i, absVal (y' i) ≤ 1)
    (h : ∀ i, absVal (y i - y' i) < 1) (q : MvPolynomial ι A) :
    absVal (eval₂ φ y q - eval₂ φ y' q) < 1 := by
  induction q using MvPolynomial.induction_on with
  | C a => rw [eval₂_C, eval₂_C, sub_self, map_zero]; exact zero_lt_one
  | add p q hp hq =>
    rw [eval₂_add, eval₂_add, add_sub_add_comm]
    exact (Valuation.map_add _ _ _).trans_lt (max_lt hp hq)
  | mul_X p i hp =>
    rw [eval₂_mul, eval₂_mul, eval₂_X, eval₂_X,
      show eval₂ φ y p * y i - eval₂ φ y' p * y' i =
        eval₂ φ y p * (y i - y' i) + (eval₂ φ y p - eval₂ φ y' p) * y' i by ring]
    refine (Valuation.map_add _ _ _).trans_lt (max_lt ?_ ?_)
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (absVal_eval₂_le_one hφ hy p)) (h i)
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' (hy' i)) hp

end Bounds

/-! ### Hensel's lemma in `Ω` -/

section HenselRoot

/-- An element of `𝒪` has absolute value at most `1`. -/
theorem absVal_coe_le_one (x : 𝒪) : absVal (x : Ω) ≤ 1 := x.2

/-- One Newton step: a point `x ∈ 𝒪` with `|P(x)| < 1` and `|P'(x)| = 1` moves by `|P(x)|` to a point `y` with `|P(y)| ≤ |P(x)| ^ 2` and `|P'(y)| = 1`. -/
theorem exists_newton_step_integer (P : Polynomial 𝒪) (x : 𝒪) (h1 : absVal ((P.eval x : 𝒪) : Ω) < 1)
    (h2 : absVal ((P.derivative.eval x : 𝒪) : Ω) = 1) :
    ∃ y : 𝒪, absVal ((P.eval y : 𝒪) : Ω) ≤ absVal ((P.eval x : 𝒪) : Ω) ^ 2 ∧
      absVal ((P.derivative.eval y : 𝒪) : Ω) = 1 ∧
      absVal ((y : Ω) - (x : Ω)) ≤ absVal ((P.eval x : 𝒪) : Ω) := by
  have hne : ((P.derivative.eval x : 𝒪) : Ω) ≠ 0 := fun h0 => by
    rw [h0, map_zero] at h2; exact zero_ne_one h2
  let w : 𝒪 := ⟨((P.derivative.eval x : 𝒪) : Ω)⁻¹, by
    show absVal _ ≤ 1
    rw [map_inv₀, h2, inv_one]⟩
  have hw : P.derivative.eval x * w = 1 := Subtype.ext (mul_inv_cancel₀ hne)
  have hwv : absVal ((w : 𝒪) : Ω) = 1 := by
    show absVal (((P.derivative.eval x : 𝒪) : Ω)⁻¹) = 1
    rw [map_inv₀, h2, inv_one]
  set h : 𝒪 := -(P.eval x * w) with hh
  have hhv : absVal ((h : 𝒪) : Ω) = absVal ((P.eval x : 𝒪) : Ω) := by
    rw [hh, Subring.coe_neg, Valuation.map_neg, Subring.coe_mul, map_mul, hwv, mul_one]
  obtain ⟨k, hk⟩ := Polynomial.binomExpansion P x h
  obtain ⟨z, hz⟩ := Polynomial.evalSubFactor P.derivative (x + h) x
  have hlin : P.eval x + P.derivative.eval x * h = 0 := by
    rw [hh, mul_neg, ← mul_assoc, mul_comm (P.derivative.eval x), mul_assoc, hw, mul_one,
      add_neg_cancel]
  refine ⟨x + h, ?_, ?_, ?_⟩
  · rw [hk, hlin, zero_add, Subring.coe_mul, map_mul, Subring.coe_pow, map_pow, hhv]
    exact mul_le_of_le_one_left' (absVal_coe_le_one k)
  · have hd : absVal (((P.derivative.eval (x + h) : 𝒪) : Ω) - ((P.derivative.eval x : 𝒪) : Ω)) <
        absVal ((P.derivative.eval x : 𝒪) : Ω) := by
      rw [← AddSubgroupClass.coe_sub, hz, add_sub_cancel_left, Subring.coe_mul, map_mul, hhv, h2]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (absVal_coe_le_one z)) h1
    rw [Valuation.map_eq_of_sub_lt _ hd, h2]
  · rw [Subring.coe_add, add_sub_cancel_left, hhv]

open Classical in
/-- **The lemma of Hensel in `Ω`.** A polynomial `P` over `𝒪` with `|P(a)| < 1` and `|P'(a)| = 1` has a root `ϑ ∈ 𝒪` with `|ϑ - a| ≤ |P(a)|`, so `|ϑ - a| < 1`. -/
theorem exists_root_of_absVal_lt (P : Polynomial 𝒪) (a : 𝒪) (h1 : absVal ((P.eval a : 𝒪) : Ω) < 1)
    (h2 : absVal ((P.derivative.eval a : 𝒪) : Ω) = 1) :
    ∃ ϑ : 𝒪, P.eval ϑ = 0 ∧ absVal ((ϑ : Ω) - (a : Ω)) ≤ absVal ((P.eval a : 𝒪) : Ω) := by
  set c := absVal ((P.eval a : 𝒪) : Ω) with hc
  let good : 𝒪 → Prop := fun x =>
    absVal ((P.eval x : 𝒪) : Ω) < 1 ∧ absVal ((P.derivative.eval x : 𝒪) : Ω) = 1
  let g : 𝒪 → 𝒪 := fun x =>
    if hx : good x then Classical.choose (exists_newton_step_integer P x hx.1 hx.2) else x
  have hg : ∀ x (hx : good x), absVal ((P.eval (g x) : 𝒪) : Ω) ≤ absVal ((P.eval x : 𝒪) : Ω) ^ 2 ∧
      absVal ((P.derivative.eval (g x) : 𝒪) : Ω) = 1 ∧
      absVal ((g x : Ω) - (x : Ω)) ≤ absVal ((P.eval x : 𝒪) : Ω) := fun x hx => by
    simp only [g, hx, dite_true]
    exact Classical.choose_spec (exists_newton_step_integer P x hx.1 hx.2)
  let s : ℕ → 𝒪 := fun n => g^[n] a
  have hs : ∀ n, s (n + 1) = g (s n) := fun n => Function.iterate_succ_apply' g n a
  have hc1 : c ≤ 1 := h1.le
  have inv : ∀ n, absVal ((P.eval (s n) : 𝒪) : Ω) ≤ c ^ (2 ^ n) ∧
      absVal ((P.derivative.eval (s n) : 𝒪) : Ω) = 1 := by
    intro n
    induction n with
    | zero => exact ⟨by simp [s, hc], h2⟩
    | succ n ih =>
      have hlt : absVal ((P.eval (s n) : 𝒪) : Ω) < 1 :=
        lt_of_le_of_lt ih.1 (lt_of_le_of_lt (pow_le_of_le_one zero_le hc1
          (pow_ne_zero n two_ne_zero)) h1)
      obtain ⟨e1, e2, -⟩ := hg (s n) ⟨hlt, ih.2⟩
      rw [hs]
      refine ⟨e1.trans ?_, e2⟩
      rw [pow_succ 2 n, pow_mul]
      exact pow_le_pow_left₀ zero_le ih.1 2
  have hstep : ∀ n, absVal ((s (n + 1) : Ω) - (s n : Ω)) ≤ c ^ (2 ^ n) := by
    intro n
    have hlt : absVal ((P.eval (s n) : 𝒪) : Ω) < 1 :=
      lt_of_le_of_lt (inv n).1 (lt_of_le_of_lt (pow_le_of_le_one zero_le hc1
        (pow_ne_zero n two_ne_zero)) h1)
    rw [hs]
    exact (hg (s n) ⟨hlt, (inv n).2⟩).2.2.trans (inv n).1
  have hanti : Antitone fun n : ℕ => c ^ (2 ^ n) := fun n m hnm =>
    pow_le_pow_of_le_one zero_le hc1 (Nat.pow_le_pow_right two_pos hnm)
  obtain ⟨ϑ, hϑ⟩ := IsSphericallyComplete.exists_forall_of_seq isSphericallyComplete_absVal
    (fun n => (s n : Ω)) (fun n => c ^ (2 ^ n)) hanti hstep
  have hϑa : absVal (ϑ - (a : Ω)) ≤ c := by simpa [s] using hϑ 0
  have hϑ1 : absVal ϑ ≤ 1 := by
    rw [show ϑ = (ϑ - (a : Ω)) + (a : Ω) by ring]
    exact (Valuation.map_add _ _ _).trans (max_le (hϑa.trans hc1) (absVal_coe_le_one a))
  refine ⟨⟨ϑ, hϑ1⟩, ?_, hϑa⟩
  have hP : ∀ n, absVal ((P.eval ⟨ϑ, hϑ1⟩ : 𝒪) : Ω) ≤ c ^ (2 ^ n) := by
    intro n
    obtain ⟨z, hz⟩ := Polynomial.evalSubFactor P ⟨ϑ, hϑ1⟩ (s n)
    have e : ((P.eval ⟨ϑ, hϑ1⟩ : 𝒪) : Ω) =
        (z : Ω) * (ϑ - (s n : Ω)) + ((P.eval (s n) : 𝒪) : Ω) := by
      rw [← sub_add_cancel (P.eval ⟨ϑ, hϑ1⟩) (P.eval (s n)), hz]
      rfl
    rw [e]
    refine (Valuation.map_add _ _ _).trans (max_le ?_ (inv n).1)
    rw [map_mul]
    exact mul_le_of_le_one_left' (absVal_coe_le_one z) |>.trans (hϑ n)
  by_contra hne
  have hpos : 0 < absVal ((P.eval ⟨ϑ, hϑ1⟩ : 𝒪) : Ω) := by
    rw [pos_iff_ne_zero, Ne, Valuation.zero_iff]
    exact fun h0 => hne (Subtype.ext h0)
  obtain ⟨n, hn⟩ := NNReal.exists_pow_lt_of_lt_one hpos h1
  exact absurd ((hP n).trans (pow_le_pow_of_le_one zero_le hc1 (Nat.lt_two_pow_self).le))
    (not_le.2 hn)

end HenselRoot

/-! ### The ideal of the open unit ball of a subring -/

section Ball

variable {B : Subring (HahnSeries ℝ κ)} (hB : B ≤ Valuation.integer (absVal (κ := κ)))

include hB in
/-- The ideal `{x ∈ B : |x| < 1}` of a subring `B ≤ 𝒪`. -/
noncomputable def ballIdeal : Ideal B where
  carrier := {x | absVal (x : Ω) < 1}
  add_mem' {x y} (hx : absVal (x : Ω) < 1) (hy : absVal (y : Ω) < 1) :=
    show absVal ((x : Ω) + (y : Ω)) < 1 from (Valuation.map_add _ _ _).trans_lt (max_lt hx hy)
  zero_mem' := show absVal ((0 : B) : Ω) < 1 by simp
  smul_mem' c x (hx : absVal (x : Ω) < 1) :=
    show absVal ((c : Ω) * (x : Ω)) < 1 by
      rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' (hB c.2)) hx

variable {hB}

theorem mem_ballIdeal {x : B} : x ∈ ballIdeal hB ↔ absVal (x : Ω) < 1 := Iff.rfl

variable (hB)

/-- The ideal of the open unit ball of a subring of `𝒪` is prime. -/
theorem isPrime_ballIdeal : (ballIdeal hB).IsPrime := by
  refine Ideal.isPrime_iff.2 ⟨fun h => ?_, fun {x y} hxy => ?_⟩
  · have h1 : (1 : B) ∈ ballIdeal hB := h ▸ Submodule.mem_top
    rw [mem_ballIdeal, Subring.coe_one, map_one] at h1
    exact lt_irrefl _ h1
  · rw [mem_ballIdeal, mem_ballIdeal]
    rw [mem_ballIdeal, Subring.coe_mul, map_mul] at hxy
    by_contra hc
    simp only [not_or, not_lt] at hc
    have hx : absVal (x : Ω) = 1 := le_antisymm (hB x.2) hc.1
    have hy : absVal (y : Ω) = 1 := le_antisymm (hB y.2) hc.2
    rw [hx, hy, one_mul] at hxy
    exact lt_irrefl _ hxy

/-- The inclusion of a subring of `𝒪` is admissible for its ball ideal. -/
theorem isAdmissiblePoint_subtype : IsAdmissiblePoint (ballIdeal hB) B.subtype :=
  ⟨fun a => hB a.2, fun _ ha => ha⟩

variable {hB} in
/-- The admissible points for the ball ideal are the local contractions. -/
theorem isAdmissiblePoint_ballIdeal_iff {π : B →+* Ω} :
    IsAdmissiblePoint (ballIdeal hB) π ↔ IsLocalContraction π := Iff.rfl

end Ball

/-! ### Extension of Hensel systems -/

section Extend

variable {A : Type u} [CommRing A] {m n : ℕ}

/-- `(y, z)` restricted to the first block is `y`. -/
theorem append_comp_castAdd {α : Type*} (y : Fin m → α) (z : Fin n → α) :
    Fin.append y z ∘ Fin.castAdd n = y :=
  funext (Fin.append_left y z)

/-- `(y, z)` restricted to the second block is `z`. -/
theorem append_comp_natAdd {α : Type*} (y : Fin m → α) (z : Fin n → α) :
    Fin.append y z ∘ Fin.natAdd m = z :=
  funext (Fin.append_right y z)

/-- An old variable is not a new variable. -/
private theorem castAdd_ne_natAdd (i : Fin m) (j : Fin n) : Fin.castAdd n i ≠ Fin.natAdd m j :=
  Fin.ne_of_val_ne (by rw [Fin.val_castAdd, Fin.val_natAdd]; have := i.isLt; omega)

/-- `pderiv` in a new variable kills a polynomial in the old variables. -/
theorem pderiv_natAdd_rename_castAdd (j : Fin n) (p : MvPolynomial (Fin m) A) :
    pderiv (Fin.natAdd m j) (rename (Fin.castAdd n) p) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [rename_C, pderiv_C]
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p i hp =>
    rw [map_mul, rename_X, Derivation.leibniz, hp, pderiv_X_of_ne (castAdd_ne_natAdd i j),
      smul_zero, smul_zero, add_zero]

/-- **The Jacobian determinant of a block lower triangular system** `(G(Y), H(Y, Z))` is `J(G) · det (∂H / ∂Z)`. -/
theorem jacobianDet_append (G : Fin m → MvPolynomial (Fin m) A)
    (H : Fin n → MvPolynomial (Fin (m + n)) A) :
    jacobianDet (Fin.append (fun i => rename (Fin.castAdd n) (G i)) H) =
      rename (Fin.castAdd n) (jacobianDet G) *
        (Matrix.of fun i j : Fin n => pderiv (Fin.natAdd m j) (H i)).det := by
  let e : Fin (m + n) ≃ Fin m ⊕ Fin n := finSumFinEquiv.symm
  rw [jacobianDet, ← Matrix.det_reindex_self e, jacobianDet, AlgHom.map_det,
    ← Matrix.det_fromBlocks_zero₁₂ _
      (Matrix.of fun (i : Fin n) (j : Fin m) => pderiv (Fin.castAdd n j) (H i))]
  congr 1
  ext (i | i) (j | j) <;>
    simp [e, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks, Fin.append_left,
      Fin.append_right, pderiv_rename (Fin.castAdd_injective m n), pderiv_natAdd_rename_castAdd,
      AlgHom.mapMatrix_apply, Matrix.map_apply]

namespace HenselSystem

variable {I : Ideal A}

/-- The **Hensel system with no variables**. -/
def empty : HenselSystem A I where
  m := 0
  G := Fin.elim0
  y₀ := Fin.elim0
  hG := fun i => i.elim0
  hJ := ⟨1, by rw [jacobianDet, Matrix.det_fin_zero, map_one, one_mul, sub_self]; exact I.zero_mem⟩

variable (p : HenselSystem A I)

/-- **The extension** of a Hensel system `p` by `n` new variables `Z` and `n` new equations `H(Y, Z)`, with a root `z₀` modulo `I` of `H(y₀, Z)` at which `det (∂H / ∂Z)` is a unit modulo `I`. -/
noncomputable def extend (H : Fin n → MvPolynomial (Fin (p.m + n)) A) (z₀ : Fin n → A)
    (hH : ∀ j, aeval (Fin.append p.y₀ z₀) (H j) ∈ I)
    (hJ : ∃ w, aeval (Fin.append p.y₀ z₀)
      (Matrix.of fun i j : Fin n => pderiv (Fin.natAdd p.m j) (H i)).det * w - 1 ∈ I) :
    HenselSystem A I where
  m := p.m + n
  G := Fin.append (fun i => rename (Fin.castAdd n) (p.G i)) H
  y₀ := Fin.append p.y₀ z₀
  hG := Fin.addCases (fun i => by
      rw [Fin.append_left, aeval_rename, append_comp_castAdd]
      exact p.hG i) fun j => by rw [Fin.append_right]; exact hH j
  hJ := by
    obtain ⟨w, hw⟩ := p.hJ
    obtain ⟨w', hw'⟩ := hJ
    refine ⟨w * w', ?_⟩
    rw [jacobianDet_append, map_mul, aeval_rename, append_comp_castAdd]
    have e : aeval p.y₀ (jacobianDet p.G) *
        aeval (Fin.append p.y₀ z₀)
          (Matrix.of fun i j : Fin n => pderiv (Fin.natAdd p.m j) (H i)).det * (w * w') - 1 =
        (aeval p.y₀ (jacobianDet p.G) * w - 1) *
          (aeval (Fin.append p.y₀ z₀)
            (Matrix.of fun i j : Fin n => pderiv (Fin.natAdd p.m j) (H i)).det * w') +
        (aeval (Fin.append p.y₀ z₀)
          (Matrix.of fun i j : Fin n => pderiv (Fin.natAdd p.m j) (H i)).det * w' - 1) := by ring
    rw [e]
    exact I.add_mem (I.mul_mem_right _ hw) hw'

theorem isSolution_extend (H : Fin n → MvPolynomial (Fin (p.m + n)) A) (z₀ : Fin n → A) hH hJ
    {π : A →+* Ω} (y : Fin p.m → Ω) (z : Fin n → Ω) :
    (p.extend H z₀ hH hJ).IsSolution π (Fin.append y z) ↔
      p.IsSolution π y ∧ (∀ j, eval₂ π (Fin.append y z) (H j) = 0) ∧
        ∀ j, absVal (z j - π (z₀ j)) < 1 := by
  simp only [IsSolution, extend, Fin.forall_fin_add, Fin.append_left, Fin.append_right,
    eval₂_rename, append_comp_castAdd]
  tauto

/-- **Two Hensel systems side by side**: the variables and equations of `q` follow those of `p`. -/
noncomputable def append (q : HenselSystem A I) : HenselSystem A I :=
  p.extend (fun i => rename (Fin.natAdd p.m) (q.G i)) q.y₀
    (fun i => by rw [aeval_rename, append_comp_natAdd]; exact q.hG i)
    (by
      obtain ⟨w, hw⟩ := q.hJ
      refine ⟨w, ?_⟩
      have e : (Matrix.of fun i j : Fin q.m =>
          pderiv (Fin.natAdd p.m j) (rename (Fin.natAdd p.m) (q.G i))) =
          (rename (R := A) (Fin.natAdd p.m)).toRingHom.mapMatrix
            (Matrix.of fun i j => pderiv j (q.G i)) := by
        ext i j
        simp [pderiv_rename (Fin.natAdd_injective _ _)]
      rw [e, ← RingHom.map_det, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_rename,
        append_comp_natAdd]
      exact hw)

/-- The solutions of two systems side by side are the pairs of solutions. -/
theorem isSolution_append (q : HenselSystem A I) {π : A →+* Ω} (y : Fin p.m → Ω)
    (z : Fin q.m → Ω) :
    (p.append q).IsSolution π (Fin.append y z) ↔ p.IsSolution π y ∧ q.IsSolution π z := by
  show (p.extend (fun i => rename (Fin.natAdd p.m) (q.G i)) q.y₀ _ _).IsSolution π
    (Fin.append y z) ↔ _
  rw [isSolution_extend]
  simp only [IsSolution, eval₂_rename, append_comp_natAdd]

/-- `π (aeval v f) = f^π (π ∘ v)`. -/
theorem apply_aeval_eq_eval₂ (π : A →+* Ω) {ι : Type*} (v : ι → A) (f : MvPolynomial ι A) :
    π (aeval v f) = eval₂ π (π ∘ v) f := by
  rw [aeval_def, eval₂_comp_left]
  rfl

/-- A solution over an admissible point lies in the closed unit polydisc. -/
theorem absVal_le_one_of_isSolution {π : A →+* Ω} (hπ : IsAdmissiblePoint I π)
    {y : Fin p.m → Ω} (hy : p.IsSolution π y) (i : Fin p.m) : absVal (y i) ≤ 1 := by
  rw [show y i = (y i - π (p.y₀ i)) + π (p.y₀ i) by ring]
  exact (Valuation.map_add _ _ _).trans (max_le (hy.2 i).le (hπ.1 _))

/-- **Extension of solutions by one equation.** Over an admissible point, a solution of `p` extends to a solution of `p` extended by one equation in one new variable. -/
theorem exists_isSolution_extend_one (H : Fin 1 → MvPolynomial (Fin (p.m + 1)) A)
    (z₀ : Fin 1 → A) hH hJ {π : A →+* Ω} (hπ : IsAdmissiblePoint I π) {y : Fin p.m → Ω}
    (hy : p.IsSolution π y) :
    ∃ z : Fin 1 → Ω, (p.extend H z₀ hH hJ).IsSolution π (Fin.append y z) := by
  have hy1 := p.absVal_le_one_of_isSolution hπ hy
  let πO : A →+* 𝒪 := π.codRestrict _ fun a => hπ.1 a
  let yO : Fin p.m → 𝒪 := fun i => ⟨y i, hy1 i⟩
  let Φ : MvPolynomial (Fin (p.m + 1)) A →+* Polynomial 𝒪 :=
    eval₂Hom (Polynomial.C.comp πO) (Fin.append (fun i => Polynomial.C (yO i)) fun _ => Polynomial.X)
  have hΦ : ∀ (f : MvPolynomial (Fin (p.m + 1)) A) (t : 𝒪),
      (((Φ f).eval t : 𝒪) : Ω) = eval₂ π (Fin.append y fun _ => (t : Ω)) f := by
    intro f t
    induction f using MvPolynomial.induction_on with
    | C a =>
      simp [Φ, πO]
      rfl
    | add f g hf hg =>
      simp only [map_add, Polynomial.eval_add, Subring.coe_add, hf, hg, eval₂_add]
    | mul_X f i hf =>
      simp only [map_mul, Polynomial.eval_mul, Subring.coe_mul, hf, eval₂_mul, eval₂_X]
      congr 1
      refine Fin.addCases (fun k => ?_) (fun k => ?_) i
      · simp [Φ, yO]
      · simp [Φ]
  have hΦ' : ∀ f : MvPolynomial (Fin (p.m + 1)) A,
      Polynomial.derivative (Φ f) = Φ (pderiv (Fin.natAdd p.m 0) f) := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C a => simp [Φ]
    | add f g hf hg => simp only [map_add, hf, hg]
    | mul_X f i hf =>
      rw [map_mul, Polynomial.derivative_mul, hf, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
        map_add, map_mul, map_mul]
      refine Fin.addCases (fun k => ?_) (fun k => ?_) i
      · rw [pderiv_X_of_ne (castAdd_ne_natAdd k 0)]
        simp [Φ]
        ring
      · rw [Subsingleton.elim k 0, pderiv_X_self]
        simp [Φ]
        ring
  set Q := Φ (H 0)
  let a : 𝒪 := πO (z₀ 0)
  have ha : (a : Ω) = π (z₀ 0) := rfl
  have hya : ∀ i, absVal ((Fin.append y fun _ : Fin 1 => (a : Ω)) i) ≤ 1 := by
    intro i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · rw [Fin.append_left]; exact hy1 i
    · rw [Fin.append_right]; exact hπ.1 _
  have hπv : ∀ i, absVal ((π ∘ Fin.append p.y₀ z₀) i) ≤ 1 := fun i => hπ.1 _
  have hclose : ∀ i, absVal ((Fin.append y fun _ : Fin 1 => (a : Ω)) i - (π ∘ Fin.append p.y₀ z₀) i) < 1 := by
    intro i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simp only [Function.comp_apply, Fin.append_left]; exact hy.2 i
    · simp only [Function.comp_apply, Fin.append_right, ha, Subsingleton.elim j 0, sub_self,
        map_zero]
      exact zero_lt_one
  have h1 : absVal ((Q.eval a : 𝒪) : Ω) < 1 := by
    rw [hΦ]
    have hd := absVal_eval₂_sub_lt hπ.1 hya hπv hclose (H 0)
    rw [← apply_aeval_eq_eval₂] at hd
    rw [show eval₂ π (Fin.append y fun _ : Fin 1 => (a : Ω)) (H 0) =
      (eval₂ π (Fin.append y fun _ : Fin 1 => (a : Ω)) (H 0) - π (aeval (Fin.append p.y₀ z₀) (H 0))) +
        π (aeval (Fin.append p.y₀ z₀) (H 0)) by ring]
    exact (Valuation.map_add _ _ _).trans_lt (max_lt hd (hπ.2 _ (hH 0)))
  have h2 : absVal ((Q.derivative.eval a : 𝒪) : Ω) = 1 := by
    obtain ⟨w, hw⟩ := hJ
    rw [Matrix.det_unique] at hw
    simp only [Matrix.of_apply] at hw
    set d := aeval (Fin.append p.y₀ z₀) (pderiv (Fin.natAdd p.m (default : Fin 1)) (H default))
    have hd1 : absVal (π d) = 1 := by
      refine le_antisymm (hπ.1 _) (not_lt.1 fun hlt => ?_)
      have hu := hπ.2 _ hw
      rw [map_sub, map_mul, map_one] at hu
      have hdw : absVal (π d * π w) < 1 :=
        (map_mul absVal _ _).trans_lt (lt_of_le_of_lt (mul_le_of_le_one_right' (hπ.1 w)) hlt)
      have : absVal (π d * π w - 1) = 1 := by
        rw [sub_eq_add_neg, Valuation.map_add_eq_of_lt_right, Valuation.map_neg, map_one]
        rwa [Valuation.map_neg, map_one]
      exact lt_irrefl _ (this ▸ hu)
    rw [hΦ', hΦ]
    have hd := absVal_eval₂_sub_lt hπ.1 hya hπv hclose (pderiv (Fin.natAdd p.m 0) (H 0))
    rw [← apply_aeval_eq_eval₂] at hd
    have hd' : absVal (eval₂ π (Fin.append y fun _ : Fin 1 => (a : Ω)) (pderiv (Fin.natAdd p.m 0) (H 0)) -
        π d) < absVal (π d) := by rw [hd1]; exact hd
    rw [Valuation.map_eq_of_sub_lt _ hd', hd1]
  obtain ⟨ϑ, hϑ, hϑa⟩ := exists_root_of_absVal_lt Q a h1 h2
  refine ⟨fun _ => (ϑ : Ω), (p.isSolution_extend H z₀ hH hJ _ _).2 ⟨hy, fun j => ?_, fun j => ?_⟩⟩
  · rw [Subsingleton.elim j 0, ← hΦ, hϑ, Subring.coe_zero]
  · rw [Subsingleton.elim j 0]; exact hϑa.trans_lt h1

end HenselSystem

end Extend

end Singularity.Charts
