/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T7NewtonHeight
import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Valuation.Basic

/-!
# Toric Newton steps (Target T7)

This module is part of the work on Target T7 (issue #685), Level 7, box B7, case D. It formalizes the exponent and lattice core of Section 11.42 of Volume 9 of the handbook, "The Newton process with toric steps". It uses the model of a step of `Singularity.Valuation.T7NewtonHeight`: a pair has a finite set `F` of exponents in `ℤ ^ (m + 1)` with coefficients `u`, a weight `w`, and a chart basis `bs` of `ℤ ^ (m + 1)` with `r₀ = bs none`. Here the exponents are `Option κ → ℤ`, and the index `none` is the index of `t`.

## Toric charts

A toric chart for the vector `n ∈ ℤ ^ m` is a chart basis with `r₀ = (-n, 1)` and with the vectors `β_i = (B_i, 0)` (Definition 11.42.1, part 1). In the Lean statements this is the pair of hypotheses `bs none = chainBasis n none` and `∀ i, bs (some i) none = 0`. The matrix `B` with the rows `B_i` is `toricMatrix bs`. The chain chart `chainBasis n` of Lemma 11.40.2 is the toric chart with `B = 1`, and here `n` can have entries of both signs.

## Main results

* `exists_toricChart` (Proposition 11.42.2, part 1): at a pair with `a(r₀) = 1`, each chart basis gives a toric chart with the same map `b` and the same weights `w(β_i)`.
* `chartC_eq_apply_none`, `chartB_chainBasis_eq_vecMul` and `isUnit_det_toricMatrix` (Proposition 11.42.2, part 2): in a toric chart `c'(α) = α_t`, `α_x + α_t n = ∑ b_i(α) B_i`, and `B ∈ GL_m(ℤ)`.
* `monomialChange`, `map_leadingLine`, `forall_dvd_map_iff` and `map_vecMul` (Proposition 11.42.2, part 3): a unimodular monomial change of coordinates maps exponents bijectively, keeps `p ℤ ^ (m + 1)`, and maps leading lines to leading lines.
* `stepColumn_eq_chain`, `stepColumn_chainBasis` and `stepColumn_eq_of_vecMul_eq` (Proposition 11.42.2, part 4): in the Laurent exponents `A = ∑ e_i B_i` of `x`, the element `f₁` of a toric step is `(c + t') ^ {p N} f'(x, x ^ n (c + t'))`. It does not depend on `B`.
* `stepWeight_eq_chain`, `isStepPoint_iff` and `isLeadingStepPoint_iff`: the new weights, the points of `f₁'` and the points of its leading line are those of the chain step with the same `n`. So a toric step is the chain step in the Laurent exponents of `x`.
* `natAbs_eq_one_iff` and `image_add_valuation_eq` (Proposition 11.42.2, part 5): `a(r₀) = 1` if and only if `ν(t) ∈ w(ℤ ^ m)`, and the values `ν(t' - r') + w(n)` for `r' ∈ k(x)` are the values `ν(t - r)` for `r ∈ k(x)`. So the distance of `t` to `k(x)` drops by exactly `w(n)`.
* `eq_sum_add_mul_zpow` (Lemma 11.42.4, part 1): `t = ψ_{<j} + x ^ {M_j} t_j` with Laurent exponents.
* `add_nsmul_le_stepWeight`, `add_sum_le` and `sum_le_sub_of_le` (Lemma 11.42.5, parts 2 and 3): `g_{j+1} ≥ g_j + h_{j+1} w(n_{j+1})`, and the bound of case A on `∑ h_j w(n_j)`.
* `sum_le_of_add_le`, `sum_le_of_caseA` and `sum_le_of_caseB` (Lemma 11.42.5, part 4, and Theorem 11.42.7): the bounds on the weighted sums, and the bound `Λ < ∞` on the partial sums of `w(n_j)`.
* `eq_chainBasis_of_unique`, `le_of_pos_unique` and `nsmul_le_sum_of_unique` (Exercise 3 and Proposition 11.42.13, the case `m = 1`): for `m = 1` each toric step is a chain step, and no arc is bounded.
* `abs_le_of_eq_zsmul` and `nsmul_abs_le_sum` (Exercise 5): if all `n_j` lie on one line `ℤ v`, then `w(n_j) ≥ |w(v)|`, and the arc is not bounded.

## What is not proved

* The rings: the identity of `f₁` with the sum of its columns, the good rings and the claim `k(x') = k(x)` as fields are not in this module. The statements are about exponents, weights and coefficients.
* The Hahn field `𝓗` and the field `𝓢` of Lemma 11.42.3, the arc argument of Lemma 11.42.4, parts 2 to 4, the rigidity Lemma 11.42.6, and the transcendence of arcs (Lemma 11.42.11, a claim) are not in Lean. So Theorem 11.42.7, Corollaries 11.42.8 and 11.42.12 and Proposition 11.42.13 are in Lean only through their lattice and arithmetic parts. Problem 11.42.14 is open.

## References

* The handbook, Volume 9, Section 11.42 (Definition 11.42.1, Proposition 11.42.2, Lemmas 11.42.4 and 11.42.5, Theorem 11.42.7, Proposition 11.42.13, Exercises 3 and 5), and Section 11.40.
-/

open Polynomial Finset Matrix

namespace Singularity

namespace T7ToricStep

open T7NewtonHeight

/-! ### The toric chart of a chart basis -/

section ToricBasis

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The shear `(b, c) ↦ (b, c + ∑ b_i s_i)` of the coordinates in `ℤ ^ (m + 1)`, with the index `none` for the last coordinate. -/
def coordShear (s : κ → ℤ) : (Option κ → ℤ) ≃ₗ[ℤ] (Option κ → ℤ) where
  toFun v o := o.elim (v none + ∑ i, v (some i) * s i) fun i => v (some i)
  invFun v o := o.elim (v none - ∑ i, v (some i) * s i) fun i => v (some i)
  map_add' v v' := by
    ext o
    cases o with
    | none =>
      simp only [Pi.add_apply, Option.elim, add_mul, sum_add_distrib]
      ring
    | some i => rfl
  map_smul' a v := by
    ext o
    cases o with
    | none =>
      simp only [Pi.smul_apply, smul_eq_mul, Option.elim, RingHom.id_apply, mul_add, mul_sum,
        mul_assoc]
    | some i => rfl
  left_inv v := by
    ext o
    cases o with
    | none => simp
    | some i => rfl
  right_inv v := by
    ext o
    cases o with
    | none => simp
    | some i => rfl

variable (bs : Module.Basis (Option κ) ℤ (Option κ → ℤ))

/-- **The toric chart of a basis** (Volume 9, the proof of Proposition 11.42.2, part 1, of the handbook). The basis `(β', r₀)` with `β'_i = β_i - β_{i,t} r₀`, where `t` is the index `none`. -/
noncomputable def toricBasis : Module.Basis (Option κ) ℤ (Option κ → ℤ) :=
  Module.Basis.ofEquivFun (bs.equivFun.trans (coordShear fun i => bs (some i) none))

omit [DecidableEq κ] in
theorem toricBasis_repr_some (α : Option κ → ℤ) (i : κ) :
    (toricBasis bs).repr α (some i) = bs.repr α (some i) := by
  simp [toricBasis, coordShear, Module.Basis.ofEquivFun_repr_apply]

omit [DecidableEq κ] in
theorem toricBasis_repr_none (α : Option κ → ℤ) :
    (toricBasis bs).repr α none =
      bs.repr α none + ∑ i, bs.repr α (some i) * bs (some i) none := by
  simp [toricBasis, coordShear, Module.Basis.ofEquivFun_repr_apply]

omit [DecidableEq κ] in
/-- The toric chart has the same map `b` as the given chart. -/
theorem chartB_toricBasis : chartB (toricBasis bs) = chartB bs := by
  funext α i
  exact toricBasis_repr_some bs α i

omit [DecidableEq κ] in
theorem toricBasis_none : toricBasis bs none = bs none := by
  apply (toricBasis bs).repr.injective
  ext o
  rw [Module.Basis.repr_self]
  cases o with
  | none => simp [toricBasis_repr_none]
  | some i => simp [toricBasis_repr_some]

theorem toricBasis_some (i : κ) :
    toricBasis bs (some i) = bs (some i) - bs (some i) none • bs none := by
  apply (toricBasis bs).repr.injective
  rw [Module.Basis.repr_self, map_sub, map_zsmul]
  ext o
  cases o with
  | none => simp [toricBasis_repr_none, Module.Basis.repr_self, Finsupp.single_apply]
  | some j => simp [toricBasis_repr_some, Module.Basis.repr_self, Finsupp.single_apply]

/-- The basis `bs` with `r₀` replaced by `-r₀`. -/
noncomputable def negBasis : Module.Basis (Option κ) ℤ (Option κ → ℤ) :=
  bs.unitsSMul fun o => o.elim (-1) fun _ => 1

omit [Fintype κ] [DecidableEq κ] in
theorem negBasis_none : negBasis bs none = -bs none := by
  simp [negBasis, Module.Basis.unitsSMul_apply]

omit [Fintype κ] [DecidableEq κ] in
theorem negBasis_some (i : κ) : negBasis bs (some i) = bs (some i) := by
  simp [negBasis, Module.Basis.unitsSMul_apply]

omit [Fintype κ] [DecidableEq κ] in
theorem chartB_negBasis : chartB (negBasis bs) = chartB bs := by
  funext α i
  simp [chartB, negBasis, Module.Basis.repr_unitsSMul]

theorem toricBasis_spec {Γ : Type*} [AddCommGroup Γ] (w : (Option κ → ℤ) →+ Γ)
    (hr : w (bs none) = 0) (h1 : bs none none = 1) :
    toricBasis bs none = bs none ∧ (∀ i, toricBasis bs (some i) none = 0) ∧
      chartB (toricBasis bs) = chartB bs ∧ ∀ i, w (toricBasis bs (some i)) = w (bs (some i)) := by
  refine ⟨toricBasis_none bs, fun i => ?_, chartB_toricBasis bs, fun i => ?_⟩
  · rw [toricBasis_some]
    simp [h1]
  · rw [toricBasis_some, map_sub, map_zsmul, hr, smul_zero, sub_zero]

/-- **Proposition 11.42.2, part 1** (Volume 9 of the handbook). Let `(β, r₀)` be a chart basis with `w(r₀) = 0` and `a(r₀) = |r_{0,t}| = 1`. Then there is a toric chart `(β', ± r₀)`: its last vector has the entry `1` at `t`, each `β'_i` has the entry `0` at `t`, it has the same map `b`, and `w(β'_i) = w(β_i)`. So the properties of Lemma 3.50.2, which are stated with `b` and the weights, hold for `β'` too. -/
theorem exists_toricChart {Γ : Type*} [AddCommGroup Γ] (w : (Option κ → ℤ) →+ Γ)
    (hr : w (bs none) = 0) (ha : (bs none none).natAbs = 1) :
    ∃ bs' : Module.Basis (Option κ) ℤ (Option κ → ℤ),
      (bs' none = bs none ∨ bs' none = -bs none) ∧ bs' none none = 1 ∧
      (∀ i, bs' (some i) none = 0) ∧ chartB bs' = chartB bs ∧
      ∀ i, w (bs' (some i)) = w (bs (some i)) := by
  have h : bs none none = 1 ∨ bs none none = -1 := by omega
  rcases h with h | h
  · obtain ⟨h1, h2, h3, h4⟩ := toricBasis_spec bs w hr h
    exact ⟨toricBasis bs, Or.inl h1, by rw [h1, h], h2, h3, h4⟩
  · have hr' : w (negBasis bs none) = 0 := by rw [negBasis_none, map_neg, hr, neg_zero]
    have h' : negBasis bs none none = 1 := by rw [negBasis_none, Pi.neg_apply, h, neg_neg]
    obtain ⟨h1, h2, h3, h4⟩ := toricBasis_spec (negBasis bs) w hr' h'
    refine ⟨toricBasis (negBasis bs), Or.inr (by rw [h1, negBasis_none]), by rw [h1, h'], h2,
      by rw [h3, chartB_negBasis], fun i => by rw [h4, negBasis_some]⟩

end ToricBasis

/-! ### The exponents of a toric chart -/

section ToricChart

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **The matrix `B` of a toric chart** (Volume 9, Definition 11.42.1, part 1, of the handbook). Its rows are the `x`-parts `B_i` of the vectors `β_i = (B_i, 0)`, so that `x'_i = x ^ {B_i}`. -/
noncomputable def toricMatrix (bs : Module.Basis (Option κ) ℤ (Option κ → ℤ)) : Matrix κ κ ℤ :=
  Matrix.of fun i j => bs (some i) (some j)

/-- The matrix with the rows `b(e_i)`. It is the inverse of `B` (`toricInv_mul`). -/
noncomputable def toricInv (bs : Module.Basis (Option κ) ℤ (Option κ → ℤ)) : Matrix κ κ ℤ :=
  Matrix.of fun i j => chartB bs (Pi.single (some i) 1) j

omit [DecidableEq κ] in
theorem eq_smul_add_sum (bs : Module.Basis (Option κ) ℤ (Option κ → ℤ)) (α : Option κ → ℤ) :
    α = chartC bs α • bs none + ∑ i, chartB bs α i • bs (some i) := by
  conv_lhs => rw [← bs.sum_repr α]
  rw [Fintype.sum_option]
  rfl

variable {bs : Module.Basis (Option κ) ℤ (Option κ → ℤ)} {n : κ → ℤ}

omit [DecidableEq κ] in
theorem chainBasis_none_none (n : κ → ℤ) : chainBasis n none none = 1 := by
  rw [chainBasis_none]
  rfl

omit [DecidableEq κ] in
theorem chainBasis_none_some (n : κ → ℤ) (i : κ) : chainBasis n none (some i) = -n i := by
  rw [chainBasis_none]
  rfl

omit [DecidableEq κ] in
/-- **Proposition 11.42.2, part 2, the exponent `c'`** (Volume 9 of the handbook). In a toric chart `c'(α) = α_t`. -/
theorem chartC_eq_apply_none (hn : bs none = chainBasis n none) (hB : ∀ i, bs (some i) none = 0)
    (α : Option κ → ℤ) : chartC bs α = α none := by
  have h := congrFun (eq_smul_add_sum bs α) none
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, hB, mul_zero,
    sum_const_zero, add_zero, hn, chainBasis_none_none, mul_one] at h
  exact h.symm

omit [DecidableEq κ] in
theorem chartC_eq_chartC_chainBasis (hn : bs none = chainBasis n none)
    (hB : ∀ i, bs (some i) none = 0) (α : Option κ → ℤ) :
    chartC bs α = chartC (chainBasis n) α := by
  rw [chartC_eq_apply_none hn hB, chartC, chainBasis_repr_none]

omit [DecidableEq κ] in
/-- **Proposition 11.42.2, part 2, the exponent `b`** (Volume 9 of the handbook). In a toric chart `α_x + α_t n = ∑ b_i(α) B_i`. The left side is the map `b` of the chain chart. -/
theorem chartB_chainBasis_eq_vecMul (hn : bs none = chainBasis n none)
    (hB : ∀ i, bs (some i) none = 0) (α : Option κ → ℤ) :
    chartB (chainBasis n) α = chartB bs α ᵥ* toricMatrix bs := by
  funext j
  have h := congrFun (eq_smul_add_sum bs α) (some j)
  rw [chartC_eq_apply_none hn hB] at h
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, hn,
    chainBasis_none_some, chartB] at h
  simp only [chartB, chainBasis_repr_some, Matrix.vecMul, dotProduct, toricMatrix, Matrix.of_apply]
  rw [h]
  ring

theorem toricInv_mul (hn : bs none = chainBasis n none) (hB : ∀ i, bs (some i) none = 0) :
    toricInv bs * toricMatrix bs = 1 := by
  ext i j
  have h := congrFun (chartB_chainBasis_eq_vecMul hn hB (Pi.single (some i) 1)) j
  rw [chartB, chainBasis_repr_some] at h
  simp only [Matrix.vecMul, dotProduct] at h
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [toricInv, toricMatrix, Matrix.of_apply] at h ⊢
  rw [← h]
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

/-- **Proposition 11.42.2, part 2, the matrix** (Volume 9 of the handbook). In a toric chart the matrix `B` lies in `GL_m(ℤ)`. -/
theorem isUnit_det_toricMatrix (hn : bs none = chainBasis n none)
    (hB : ∀ i, bs (some i) none = 0) : IsUnit (toricMatrix bs).det :=
  Matrix.isUnit_det_of_left_inverse (toricInv_mul hn hB)

theorem toricMatrix_mul_toricInv (hn : bs none = chainBasis n none)
    (hB : ∀ i, bs (some i) none = 0) : toricMatrix bs * toricInv bs = 1 := by
  rw [← Matrix.inv_eq_left_inv (toricInv_mul hn hB)]
  exact Matrix.mul_nonsing_inv _ (isUnit_det_toricMatrix hn hB)

/-- In a toric chart `b(α) = e` if and only if `α_x + α_t n = ∑ e_i B_i`. -/
theorem chartB_eq_iff (hn : bs none = chainBasis n none) (hB : ∀ i, bs (some i) none = 0)
    (α : Option κ → ℤ) (e : κ → ℤ) :
    chartB bs α = e ↔ chartB (chainBasis n) α = e ᵥ* toricMatrix bs := by
  rw [chartB_chainBasis_eq_vecMul hn hB]
  constructor
  · rintro rfl
    rfl
  · intro h
    have h' := congrArg (· ᵥ* toricInv bs) h
    simpa only [Matrix.vecMul_vecMul, toricMatrix_mul_toricInv hn hB, Matrix.vecMul_one] using h'

/-- The map `e ↦ ∑ e_i B_i` of a toric chart is injective. -/
theorem vecMul_injective (hn : bs none = chainBasis n none) (hB : ∀ i, bs (some i) none = 0) :
    Function.Injective fun e : κ → ℤ => e ᵥ* toricMatrix bs := by
  intro e e' h
  have h' := congrArg (· ᵥ* toricInv bs) h
  simpa only [Matrix.vecMul_vecMul, toricMatrix_mul_toricInv hn hB, Matrix.vecMul_one] using h'

omit [DecidableEq κ] in
theorem forall_dvd_vecMul (M : Matrix κ κ ℤ) {p : ℤ} {v : κ → ℤ} (h : ∀ i, p ∣ v i) (j : κ) :
    p ∣ (v ᵥ* M) j := by
  simp only [Matrix.vecMul, dotProduct]
  exact Finset.dvd_sum fun i _ => (h i).mul_right _

/-- In a toric chart `e ∈ p ℤ ^ m` if and only if `∑ e_i B_i ∈ p ℤ ^ m`, because `B` is unimodular. -/
theorem forall_dvd_iff (hn : bs none = chainBasis n none) (hB : ∀ i, bs (some i) none = 0)
    (p : ℤ) (e : κ → ℤ) : (∀ i, p ∣ e i) ↔ ∀ j, p ∣ (e ᵥ* toricMatrix bs) j := by
  refine ⟨fun h => forall_dvd_vecMul _ h, fun h i => ?_⟩
  have he : e = (e ᵥ* toricMatrix bs) ᵥ* toricInv bs := by
    rw [Matrix.vecMul_vecMul, toricMatrix_mul_toricInv hn hB, Matrix.vecMul_one]
  rw [he]
  exact forall_dvd_vecMul _ h i

variable {k : Type*} [Field k]

omit [DecidableEq κ] in
/-- **The Laurent form of a chain step** (Volume 9, Proposition 11.42.2, part 4, of the handbook). In the chain chart of `n ∈ ℤ ^ m`, the column of `f₁` at the Laurent exponent `A` of `x` is `∑_{α_x + α_t n = A} u_α (c + t') ^ {p N + α_t}`. So `f₁ = (c + t') ^ {p N} f'(x, x ^ n (c + t'))`. -/
theorem stepColumn_chainBasis (F : Finset (Option κ → ℤ)) (u : (Option κ → ℤ) → k) (p N : ℕ)
    (c : k) (A : κ → ℤ) :
    stepColumn (chainBasis n) F u p N c A =
      ∑ α ∈ F with (fun j => α (some j) + α none * n j) = A,
        C (u α) * (X + C c) ^ ((p : ℤ) * N + α none).toNat := by
  have h : ∀ α : Option κ → ℤ, chartB (chainBasis n) α = fun j => α (some j) + α none * n j := by
    intro α
    funext j
    rw [chartB, chainBasis_repr_some]
  simp only [stepColumn, chartC, chainBasis_repr_none, h]

/-- **Proposition 11.42.2, part 4** (Volume 9 of the handbook). In a toric chart for `n`, the column of `f₁` at the exponent `e` of `x'` is the column of the chain step for `n` at the Laurent exponent `∑ e_i B_i` of `x`. -/
theorem stepColumn_eq_chain (hn : bs none = chainBasis n none) (hB : ∀ i, bs (some i) none = 0)
    (F : Finset (Option κ → ℤ)) (u : (Option κ → ℤ) → k) (p N : ℕ) (c : k) (e : κ → ℤ) :
    stepColumn bs F u p N c e = stepColumn (chainBasis n) F u p N c (e ᵥ* toricMatrix bs) := by
  simp only [stepColumn, Finset.sum_filter, chartB_eq_iff hn hB, chartC_eq_chartC_chainBasis hn hB]

/-- **Proposition 11.42.2, part 4, the independence of `B`** (Volume 9 of the handbook). Let `bs` and `bs'` be two toric charts for the same `n`. If the exponents `e` of `x'` and `e'` of `x''` give the same Laurent exponent of `x`, then the two steps have the same column there. So the element `f₁`, read in the Laurent exponents of `x`, does not depend on `B`. -/
theorem stepColumn_eq_of_vecMul_eq {bs' : Module.Basis (Option κ) ℤ (Option κ → ℤ)}
    (hn : bs none = chainBasis n none) (hB : ∀ i, bs (some i) none = 0)
    (hn' : bs' none = chainBasis n none) (hB' : ∀ i, bs' (some i) none = 0)
    (F : Finset (Option κ → ℤ)) (u : (Option κ → ℤ) → k) (p N : ℕ) (c : k) {e e' : κ → ℤ}
    (h : e ᵥ* toricMatrix bs = e' ᵥ* toricMatrix bs') :
    stepColumn bs F u p N c e = stepColumn bs' F u p N c e' := by
  rw [stepColumn_eq_chain hn hB, stepColumn_eq_chain hn' hB', h]

theorem sum_smul_eq_chain (hB : ∀ i, bs (some i) none = 0) (e : κ → ℤ) :
    ∑ i, e i • bs (some i) = ∑ j, (e ᵥ* toricMatrix bs) j • chainBasis n (some j) := by
  funext o
  cases o with
  | none => simp [Finset.sum_apply, hB, chainBasis_some]
  | some j =>
    simp [Finset.sum_apply, chainBasis_some, Pi.single_apply, Matrix.vecMul, dotProduct,
      toricMatrix]

variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ]

omit [LinearOrder Γ] in
/-- **The new weight in a toric step** (Volume 9, Proposition 11.42.2, part 2, of the handbook). The weight `ν(x' ^ e) = w(∑ e_i B_i)` of a monomial of the toric step is the weight of the monomial `x ^ {∑ e_i B_i}` of the chain step. -/
theorem stepWeight_eq_chain (hB : ∀ i, bs (some i) none = 0) (w : (Option κ → ℤ) →+ Γ) (τ : Γ)
    (e : κ → ℤ) (j : ℕ) :
    stepWeight bs w τ e j = stepWeight (chainBasis n) w τ (e ᵥ* toricMatrix bs) j := by
  rw [stepWeight, stepWeight, sum_smul_eq_chain hB]

/-- The points of `f₁'` of a toric step are the points of `f₁'` of the chain step, read in the Laurent exponents of `x`. -/
theorem isStepPoint_iff (hn : bs none = chainBasis n none) (hB : ∀ i, bs (some i) none = 0)
    {F : Finset (Option κ → ℤ)} {u : (Option κ → ℤ) → k} {p N : ℕ} {c : k} {e : κ → ℤ}
    {j : ℕ} :
    IsStepPoint bs F u p N c e j ↔
      IsStepPoint (chainBasis n) F u p N c (e ᵥ* toricMatrix bs) j := by
  unfold IsStepPoint
  rw [stepColumn_eq_chain hn hB, forall_dvd_iff hn hB]

/-- **A toric step is the chain step in the Laurent exponents** (Volume 9, the remark after Proposition 11.42.2, of the handbook). The points of the leading line of `f₁'` of a toric step for `n` are, under `e ↦ ∑ e_i B_i`, the points of the leading line of `f₁'` of the chain step for `n`. So the leading line, its height and the condition to stop do not depend on `B`. -/
theorem isLeadingStepPoint_iff [IsOrderedAddMonoid Γ] (hn : bs none = chainBasis n none)
    (hB : ∀ i, bs (some i) none = 0) {w : (Option κ → ℤ) →+ Γ} {F : Finset (Option κ → ℤ)}
    {u : (Option κ → ℤ) → k} {p N : ℕ} {c : k} {τ : Γ} {e : κ → ℤ} {j : ℕ} :
    IsLeadingStepPoint bs w F u p N c τ e j ↔
      IsLeadingStepPoint (chainBasis n) w F u p N c τ (e ᵥ* toricMatrix bs) j := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(isStepPoint_iff hn hB).1 h1, fun e' j' h' => ?_⟩
    have he' : e' = (e' ᵥ* toricInv bs) ᵥ* toricMatrix bs := by
      rw [Matrix.vecMul_vecMul, toricInv_mul hn hB, Matrix.vecMul_one]
    rw [he'] at h'
    rw [he', ← stepWeight_eq_chain hB, ← stepWeight_eq_chain hB]
    exact h2 _ _ ((isStepPoint_iff hn hB).2 h')
  · rintro ⟨h1, h2⟩
    refine ⟨(isStepPoint_iff hn hB).2 h1, fun e' j' h' => ?_⟩
    rw [stepWeight_eq_chain hB w τ e j, stepWeight_eq_chain hB w τ e' j']
    exact h2 _ _ ((isStepPoint_iff hn hB).1 h')

end ToricChart

/-! ### Monomial changes of coordinates -/

section Change

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **The map `λ` of a monomial change** (Volume 9, Proposition 11.42.2, part 3, of the handbook). Let `C ∈ GL_m(ℤ)` and `y_i = x ^ {C_i}`. The term `u y ^ b t ^ j` is the term `u x ^ {∑ b_i C_i} t ^ j`, so the exponents change by `λ(b, j) = (∑ b_i C_i, j)`. -/
noncomputable def monomialChange (C : Matrix κ κ ℤ) (hC : IsUnit C.det) :
    (Option κ → ℤ) ≃ₗ[ℤ] (Option κ → ℤ) where
  toFun α o := o.elim (α none) fun j => ((fun i => α (some i)) ᵥ* C) j
  invFun α o := o.elim (α none) fun j => ((fun i => α (some i)) ᵥ* C⁻¹) j
  map_add' α β := by
    ext o
    cases o with
    | none => rfl
    | some j =>
      simp only [Matrix.vecMul, dotProduct, Option.elim, Pi.add_apply, add_mul, sum_add_distrib]
  map_smul' a α := by
    ext o
    cases o with
    | none => rfl
    | some j =>
      simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
        Option.elim, mul_assoc, mul_sum]
  left_inv α := by
    ext o
    cases o with
    | none => rfl
    | some j =>
      have : ((fun i => α (some i)) ᵥ* C) ᵥ* C⁻¹ = fun i => α (some i) := by
        rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hC, Matrix.vecMul_one]
      simpa using congrFun this j
  right_inv α := by
    ext o
    cases o with
    | none => rfl
    | some j =>
      have : ((fun i => α (some i)) ᵥ* C⁻¹) ᵥ* C = fun i => α (some i) := by
        rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hC, Matrix.vecMul_one]
      simpa using congrFun this j

theorem monomialChange_none (C : Matrix κ κ ℤ) (hC : IsUnit C.det) (α : Option κ → ℤ) :
    monomialChange C hC α none = α none :=
  rfl

theorem monomialChange_some (C : Matrix κ κ ℤ) (hC : IsUnit C.det) (α : Option κ → ℤ) (j : κ) :
    monomialChange C hC α (some j) = ((fun i => α (some i)) ᵥ* C) j :=
  rfl

omit [DecidableEq κ] in
/-- **Proposition 11.42.2, part 3, the weight** (Volume 9 of the handbook). The weight of `y ^ b` is `∑ b_i w(C_i) = w(∑ b_i C_i)`. So the weight of `G` is `W ∘ λ`. -/
theorem map_vecMul {Γ : Type*} [AddCommGroup Γ] (w : (κ → ℤ) →+ Γ) (C : Matrix κ κ ℤ)
    (b : κ → ℤ) : w (b ᵥ* C) = ∑ i, b i • w (C i) := by
  have h : b ᵥ* C = ∑ i, b i • C i := by
    funext j
    simp [Matrix.vecMul, dotProduct, Finset.sum_apply]
  rw [h, map_sum]
  exact sum_congr rfl fun i _ => map_zsmul w (b i) (C i)

/-- **Proposition 11.42.2, part 3, the lattice** (Volume 9 of the handbook). A linear bijection of `ℤ ^ ι`, in particular the map `λ` of a monomial change, keeps the lattice `p ℤ ^ ι`. -/
theorem forall_dvd_map_iff {ι : Type*} (L : (ι → ℤ) ≃ₗ[ℤ] (ι → ℤ)) (p : ℤ) (α : ι → ℤ) :
    (∀ o, p ∣ L α o) ↔ ∀ o, p ∣ α o := by
  have key : ∀ (L : (ι → ℤ) ≃ₗ[ℤ] (ι → ℤ)) (α : ι → ℤ), (∀ o, p ∣ α o) → ∀ o, p ∣ L α o := by
    intro L α h o
    choose β hβ using h
    have hα : α = p • β := funext fun o => by rw [Pi.smul_apply, smul_eq_mul, ← hβ o]
    rw [hα, map_zsmul, Pi.smul_apply, smul_eq_mul]
    exact dvd_mul_right _ _
  refine ⟨fun h => ?_, key L α⟩
  have := key L.symm (L α) h
  rwa [LinearEquiv.symm_apply_apply] at this

/-- **Proposition 11.42.2, part 3, the leading line** (Volume 9 of the handbook). Let `λ` be a bijection of the exponents. The leading line of a set `F` for the weight `W ∘ λ` is mapped by `λ` onto the leading line of `λ(F)` for the weight `W`. So the leading lines of `G` and of `g` correspond. -/
theorem map_leadingLine {A B Γ : Type*} [LinearOrder Γ] (e : A ≃ B) (W : B → Γ)
    (F : Finset A) :
    (leadingLine (W ∘ e) F).map e.toEmbedding = leadingLine W (F.map e.toEmbedding) := by
  ext b
  simp only [mem_map, mem_leadingLine, Equiv.coe_toEmbedding, Function.comp_apply]
  constructor
  · rintro ⟨a, ⟨ha, hmin⟩, rfl⟩
    exact ⟨⟨a, ha, rfl⟩, by rintro _ ⟨a', ha', rfl⟩; exact hmin a' ha'⟩
  · rintro ⟨⟨a, ha, rfl⟩, hmin⟩
    exact ⟨a, ⟨ha, fun a' ha' => hmin _ ⟨a', ha', rfl⟩⟩, rfl⟩

end Change

/-! ### The condition `a(r₀) = 1` and the distance -/

section Distance

/-- **Proposition 11.42.2, part 5, the last claim** (Volume 9 of the handbook). Let `w(r₀) = 0`, and let `w` be injective on the exponents with `α_t = 0`. Then `a(r₀) = 1` if and only if `ν(t) = w(n)` for some `n` with `n_t = 0`, that is, `ν(t) ∈ w(ℤ ^ m)`. -/
theorem natAbs_eq_one_iff {ι κ Γ : Type*} [DecidableEq ι] [AddCommGroup Γ]
    (bs : Module.Basis (Option κ) ℤ (ι → ℤ)) (w : (ι → ℤ) →+ Γ) (hr : w (bs none) = 0) {o : ι}
    (hx : ∀ α : ι → ℤ, α o = 0 → w α = 0 → α = 0) :
    (bs none o).natAbs = 1 ↔ ∃ n : ι → ℤ, n o = 0 ∧ w n = w (Pi.single o 1) := by
  constructor
  · intro ha
    obtain ⟨n, hn, hw, -⟩ := exists_eq_single_sub w hr ha
    exact ⟨n, hn, hw⟩
  · rintro ⟨n, hn, hw⟩
    have hd : w (Pi.single o 1 - n) = 0 := by rw [map_sub, hw, sub_self]
    have hb : chartB bs (Pi.single o 1 - n) = chartB bs 0 := by
      rw [chartB_eq_zero bs hr hx hd]
      funext i
      simp [chartB]
    have h := congrFun (eq_add_of_chartB_eq bs hb) o
    simp only [Pi.sub_apply, Pi.single_eq_same, hn, sub_zero, Pi.add_apply, Pi.zero_apply,
      zero_add, Pi.smul_apply, smul_eq_mul] at h
    have h' := congrArg Int.natAbs h
    rw [Int.natAbs_mul, Int.natAbs_one] at h'
    exact Nat.eq_one_of_mul_eq_one_left h'.symm

/-- **Proposition 11.42.2, part 5, the distance** (Volume 9 of the handbook). Let `t = x ^ n (c + t')`, with `x ^ n` and `c` in a subfield `L`, for example `L = k(x)`. Then the values `ν(t' - r') + ν(x ^ n)` for `r' ∈ L` are exactly the values `ν(t - r)` for `r ∈ L`. So `dist(t', L) = dist(t, L) - w(n)`. -/
theorem image_add_valuation_eq {K Γ₀ : Type*} [Field K] [LinearOrderedAddCommMonoidWithTop Γ₀]
    (v : AddValuation K Γ₀) (L : Subfield K) {t t' xn c : K} (ht : t = xn * (c + t'))
    (hxn : xn ∈ L) (hxn0 : xn ≠ 0) (hc : c ∈ L) :
    (fun r => v (t' - r) + v xn) '' (L : Set K) = (fun r => v (t - r)) '' (L : Set K) := by
  ext γ
  constructor
  · rintro ⟨r, hr, rfl⟩
    refine ⟨xn * (c + r), L.mul_mem hxn (L.add_mem hc hr), ?_⟩
    simp only
    rw [← AddValuation.map_mul, ht]
    congr 1
    ring
  · rintro ⟨r, hr, rfl⟩
    refine ⟨r * xn⁻¹ - c, L.sub_mem (L.mul_mem hr (L.inv_mem hxn)) hc, ?_⟩
    simp only
    rw [← AddValuation.map_mul, ht]
    congr 1
    field_simp
    ring

/-- **Lemma 11.42.4, part 1, the identity** (Volume 9 of the handbook). Let `t_j = x ^ {n_j} (c_j + t_{j+1})` with Laurent exponents `n_j ∈ ℤ ^ m`, and let `M_0 = 0` and `M_{j+1} = M_j + n_j`. Then `t_0 = ∑_{i < j} c_i x ^ {M_{i+1}} + x ^ {M_j} t_j`. -/
theorem eq_sum_add_mul_zpow {κ R : Type*} [Fintype κ] [CommRing R] (x : κ → Rˣ)
    (n M : ℕ → κ → ℤ) (c t : ℕ → R) (hM0 : M 0 = 0) (hM : ∀ j, M (j + 1) = M j + n j)
    (ht : ∀ j, t j = ((∏ i, x i ^ n j i : Rˣ) : R) * (c j + t (j + 1))) (j : ℕ) :
    t 0 = ∑ i ∈ range j, c i * ((∏ l, x l ^ M (i + 1) l : Rˣ) : R) +
      ((∏ l, x l ^ M j l : Rˣ) : R) * t j := by
  induction j with
  | zero => simp [hM0]
  | succ j ih =>
    rw [ih, sum_range_succ, ht j, hM j]
    simp only [Pi.add_apply, _root_.zpow_add, prod_mul_distrib, Units.val_mul]
    ring

end Distance

/-! ### The invariants along a toric process -/

section Invariants

variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-- **Lemma 11.42.5, part 2, the second claim** (Volume 9 of the handbook). Let `g ≤ w(α)` for each exponent `α` of `f'`, so that `g` bounds the smallest weight `g_j`. Then each point `(e, l)` of `f₁'` has the new weight at least `g + l τ`, where `τ = ν(t')`. For the top point of the new leading line, `l = h_{j+1}` and `τ = w(n_{j+1})`, so `g_{j+1} ≥ g_j + h_{j+1} w(n_{j+1})`. -/
theorem add_nsmul_le_stepWeight {ι κ : Type*} [Fintype κ] {bs : Module.Basis (Option κ) ℤ (ι → ℤ)}
    {k : Type*} [Field k] {w : (ι → ℤ) →+ Γ} (hr : w (bs none) = 0) {F : Finset (ι → ℤ)}
    {u : (ι → ℤ) → k} {p N : ℕ} {c : k} {τ : Γ} {e : κ → ℤ} {l : ℕ}
    (h : IsStepPoint bs F u p N c e l) {g : Γ} (hg : ∀ α ∈ F, g ≤ w α) :
    g + l • τ ≤ stepWeight bs w τ e l := by
  obtain ⟨α, hα, rfl⟩ := exists_of_isStepPoint h
  rw [stepWeight, ← map_eq_map_sum_chartB bs w hr]
  exact add_le_add (hg α hα) le_rfl

/-- **Lemma 11.42.5, part 2, the sum** (Volume 9 of the handbook). If `g_{j+1} ≥ g_j + a_{j+1}` for each `j`, then `g_J ≥ g_0 + ∑_{j=1}^J a_j`. -/
theorem add_sum_le (g a : ℕ → Γ) (h : ∀ j, g j + a (j + 1) ≤ g (j + 1)) (J : ℕ) :
    g 0 + ∑ j ∈ range J, a (j + 1) ≤ g J := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [sum_range_succ, ← add_assoc]
    exact (add_le_add ih le_rfl).trans (h J)

/-- **Lemma 11.42.5, part 3** (Volume 9 of the handbook). In case A, `g_j ≤ W = w(δ_i f̂)` for each `j`. With `g_{j+1} ≥ g_j + a_{j+1}` this gives `∑_{j=1}^J a_j ≤ W - g_0` for each `J`, where `a_j = h_j w(n_j)`. -/
theorem sum_le_sub_of_le (g a : ℕ → Γ) (h : ∀ j, g j + a (j + 1) ≤ g (j + 1)) {W : Γ}
    (hW : ∀ j, g j ≤ W) (J : ℕ) : ∑ j ∈ range J, a (j + 1) ≤ W - g 0 :=
  le_sub_iff_add_le'.2 ((add_sum_le g a h J).trans (hW J))

/-- **Lemma 11.42.5, part 4, the sum** (Volume 9 of the handbook). In case B, `D_{j+1} ≤ D_j - a_{j+1}` and `D_j ≥ 0` for each `j`. Then `∑_{j=1}^J a_j ≤ D_0` for each `J`, where `a_j = (h_j - 1) w(n_j)`. -/
theorem sum_le_of_add_le (D a : ℕ → Γ) (hD : ∀ j, D (j + 1) + a (j + 1) ≤ D j)
    (hD0 : ∀ j, 0 ≤ D j) (J : ℕ) : ∑ j ∈ range J, a (j + 1) ≤ D 0 := by
  have key : ∀ J, D J + ∑ j ∈ range J, a (j + 1) ≤ D 0 := by
    intro J
    induction J with
    | zero => simp
    | succ J ih =>
      calc D (J + 1) + ∑ j ∈ range (J + 1), a (j + 1)
          = (D (J + 1) + a (J + 1)) + ∑ j ∈ range J, a (j + 1) := by
            rw [sum_range_succ]
            abel
        _ ≤ D J + ∑ j ∈ range J, a (j + 1) := add_le_add (hD J) le_rfl
        _ ≤ D 0 := ih
  exact (le_add_of_nonneg_left (hD0 J)).trans (key J)

theorem le_nsmul_of_one_le {h : ℕ} (hh : 1 ≤ h) {τ : Γ} (hτ : 0 ≤ τ) : τ ≤ h • τ := by
  obtain ⟨m, rfl⟩ : ∃ m, h = m + 1 := ⟨h - 1, by omega⟩
  rw [succ_nsmul]
  exact le_add_of_nonneg_left (nsmul_nonneg hτ m)

/-- **Theorem 11.42.7, case A, the bound** (Volume 9 of the handbook). Let `g_{j+1} ≥ g_j + h_{j+1} w(n_{j+1})`, `g_j ≤ W`, `h_j ≥ 1` and `w(n_j) ≥ 0` for each `j`. Then `∑_{j=1}^J w(n_j) ≤ W - g_0` for each `J`. So the bound `Λ = ∑_j w(n_j)` of the arc is finite. -/
theorem sum_le_of_caseA (g τ : ℕ → Γ) (h : ℕ → ℕ)
    (hg : ∀ j, g j + h (j + 1) • τ (j + 1) ≤ g (j + 1)) {W : Γ} (hW : ∀ j, g j ≤ W)
    (hh : ∀ j, 1 ≤ h j) (hτ : ∀ j, 0 ≤ τ j) (J : ℕ) :
    ∑ j ∈ range J, τ (j + 1) ≤ W - g 0 :=
  (sum_le_sum fun j _ => le_nsmul_of_one_le (hh (j + 1)) (hτ (j + 1))).trans
    (sum_le_sub_of_le g (fun j => h j • τ j) hg hW J)

/-- **Theorem 11.42.7, case B, the bound** (Volume 9 of the handbook). Let `D_{j+1} + (h_{j+1} - 1) w(n_{j+1}) ≤ D_j`, `D_j ≥ 0`, `h_j ≥ 2` and `w(n_j) ≥ 0` for each `j`. Then `∑_{j=1}^J w(n_j) ≤ D_0` for each `J`. So the bound `Λ` of the arc is finite. -/
theorem sum_le_of_caseB (D τ : ℕ → Γ) (h : ℕ → ℕ)
    (hD : ∀ j, D (j + 1) + (h (j + 1) - 1) • τ (j + 1) ≤ D j) (hD0 : ∀ j, 0 ≤ D j)
    (hh : ∀ j, 2 ≤ h j) (hτ : ∀ j, 0 ≤ τ j) (J : ℕ) : ∑ j ∈ range J, τ (j + 1) ≤ D 0 :=
  (sum_le_sum fun j _ => le_nsmul_of_one_le (by have := hh (j + 1); omega) (hτ (j + 1))).trans
    (sum_le_of_add_le D (fun j => (h j - 1) • τ j) hD hD0 J)

end Invariants

/-! ### Arcs on one line and the case `m = 1` -/

section Line

variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-- **Exercise 5, the first claim** (Volume 9, Section 11.42, of the handbook). If `n = k v` for some `k ∈ ℤ` and `w(n) > 0`, then `w(n) ≥ |w(v)|`. -/
theorem abs_le_of_eq_zsmul {A : Type*} [AddCommGroup A] (w : A →+ Γ) {v n : A} {k : ℤ}
    (hn : n = k • v) (hpos : 0 < w n) : |w v| ≤ w n := by
  subst hn
  rw [map_zsmul] at hpos ⊢
  have hk : k ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hpos
    exact lt_irrefl _ hpos
  have h1 : 0 ≤ (|k| - 1) • |w v| := zsmul_nonneg (abs_nonneg _) (by have := Int.one_le_abs hk; omega)
  have h2 : |k| • |w v| = (|k| - 1) • |w v| + |w v| := by
    rw [sub_zsmul, one_zsmul]
    abel
  calc |w v| ≤ (|k| - 1) • |w v| + |w v| := le_add_of_nonneg_left h1
    _ = |k • w v| := by rw [abs_zsmul, h2]
    _ = k • w v := abs_of_pos hpos

/-- **Exercise 5, the bound** (Volume 9, Section 11.42, of the handbook). If all `n_j` lie on one line `ℤ v` and `w(n_j) > 0`, then `∑_{j < J} w(n_j) ≥ J |w(v)|`. Here `|w(v)| > 0`, so the arc is not bounded. -/
theorem nsmul_abs_le_sum {A : Type*} [AddCommGroup A] (w : A →+ Γ) (v : A) (n : ℕ → A)
    (k : ℕ → ℤ) (hn : ∀ j, n j = k j • v) (hpos : ∀ j, 0 < w (n j)) (J : ℕ) :
    J • |w v| ≤ ∑ j ∈ range J, w (n j) := by
  have := card_nsmul_le_sum (range J) (fun j => w (n j)) |w v|
    fun j _ => abs_le_of_eq_zsmul w (hn j) (hpos j)
  rwa [card_range] at this

variable {κ : Type*} [Unique κ]

/-- **Proposition 11.42.13, the case `m = 1`** (Volume 9 of the handbook). Let `m = 1` and `w(e) > 0`. Each `n ∈ ℤ` with `w(n) > 0` has `n ≥ 1`, so `w(n) ≥ w(e)`. -/
theorem le_of_pos_unique (w : (κ → ℤ) →+ Γ) (he : 0 < w (Pi.single default 1)) {n : κ → ℤ}
    (hn : 0 < w n) : w (Pi.single default 1) ≤ w n := by
  have hv : n = n default • (Pi.single default 1 : κ → ℤ) := by
    funext i
    rw [Subsingleton.elim i default]
    simp
  rw [hv, map_zsmul] at hn ⊢
  have h0 : 0 < n default := by
    by_contra h
    have : n default • w (Pi.single default 1) ≤ (0 : ℤ) • w (Pi.single default 1) :=
      (zsmul_le_zsmul_iff_left he).2 (by omega)
    rw [zero_smul] at this
    exact absurd hn (not_lt.2 this)
  calc w (Pi.single default 1) = (1 : ℤ) • w (Pi.single default 1) := (one_zsmul _).symm
    _ ≤ n default • w (Pi.single default 1) := (zsmul_le_zsmul_iff_left he).2 (by omega)

/-- **Proposition 11.42.13 and Exercise 3, no bounded arc for `m = 1`** (Volume 9 of the handbook). Let `m = 1` and `w(e) > 0`. If `w(n_j) > 0` for each `j`, then `∑_{j < J} w(n_j) ≥ J w(e)`. So `Λ = ∞`. -/
theorem nsmul_le_sum_of_unique (w : (κ → ℤ) →+ Γ) (he : 0 < w (Pi.single default 1))
    (n : ℕ → κ → ℤ) (hn : ∀ j, 0 < w (n j)) (J : ℕ) :
    J • w (Pi.single default 1) ≤ ∑ j ∈ range J, w (n j) := by
  have := card_nsmul_le_sum (range J) (fun j => w (n j)) (w (Pi.single default 1))
    fun j _ => le_of_pos_unique w he (hn j)
  rwa [card_range] at this

/-- **Exercise 3, the toric step for `m = 1`** (Volume 9, Section 11.42, of the handbook). Let `m = 1`, and let `bs` be a toric chart for `n` with `w(β_1) > 0`, where `w(e_1) > 0`. Then `B = (1)`, and `bs` is the chain chart for `n`. So each toric step is a chain step. -/
theorem eq_chainBasis_of_unique [Fintype κ] [DecidableEq κ]
    {bs : Module.Basis (Option κ) ℤ (Option κ → ℤ)} {n : κ → ℤ}
    (hn : bs none = chainBasis n none) (hB : ∀ i, bs (some i) none = 0)
    (w : (Option κ → ℤ) →+ Γ) (he : 0 < w (Pi.single (some default) 1))
    (hpos : 0 < w (bs (some default))) : bs = chainBasis n := by
  set b := bs (some default) (some default) with hbdef
  have hv : bs (some default) = b • (Pi.single (some default) 1 : Option κ → ℤ) := by
    funext o
    cases o with
    | none => simp [hB]
    | some i =>
      rw [Subsingleton.elim i default]
      simp [b]
  have hu : IsUnit b := by
    have := isUnit_det_toricMatrix hn hB
    rwa [Matrix.det_unique] at this
  rcases Int.isUnit_iff.1 hu with h | h
  · apply Module.Basis.eq_of_apply_eq
    intro o
    cases o with
    | none => exact hn
    | some i =>
      rw [Subsingleton.elim i default, hv, h, one_smul, chainBasis_some]
  · exfalso
    rw [hv, h, map_zsmul, neg_one_zsmul] at hpos
    exact lt_asymm he (neg_pos.1 hpos)

end Line

end T7ToricStep

end Singularity
