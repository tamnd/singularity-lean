/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.MvPolynomial.Equiv
import Singularity.Charts.Proof.RationalGauss

/-!
# Fibred shifts within the tolerance

Lemma Fib of the proof of Statement C (Volume 10, Section 21.3, issue #1435). Let
`z = (z_0, z_1, ..., z_e)` be a tuple in `Ω` and `s ∈ Ω` with `|s| < |z_0 - φ|` for every `φ`
algebraic over `F(z_1, ..., z_e)`, that is, `|s|` is below the distance from `z_0` to the
algebraic closure of `F(z_{≥1})`, or equal to it when that distance is not attained. Then the
shift `z_0 ↦ z_0 + s` keeps the type of `z` over `F`: `|p(z_0 + s, z_{≥1})| = |p(z)|` for every
polynomial `p` over `F`.

## Main results

* `Charts.absVal_eval_update_add_of_lt`: Lemma Fib.

## The proof

The polynomial `q(Y) = p(Y, z_{≥1})` has coefficients in `E = F(z_{≥1})`. If it is zero, both sides
vanish. Otherwise it splits over the algebraically closed field `Ω` as `b ∏_j (Y - φ_j)`, with
every `φ_j` algebraic over `E`. For each root, `|s| < |z_0 - φ_j|` gives
`|z_0 + s - φ_j| = |z_0 - φ_j|` by the strict triangle equality, so the two products agree.
-/

open NNReal

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- **Lemma Fib.** If `|s| < |z_0 - φ|` for every `φ` algebraic over `F(z_1, ..., z_e)`, then
`|p(z_0 + s, z_1, ..., z_e)| = |p(z)|` for every polynomial `p` with coefficients in `F`. -/
theorem absVal_eval_update_add_of_lt [IsAlgClosed κ] {F : IntermediateField k (HahnSeries ℝ κ)}
    {e : ℕ} (z : Fin (e + 1) → HahnSeries ℝ κ) (s : HahnSeries ℝ κ)
    (htol : ∀ φ : HahnSeries ℝ κ, IsAlgebraic (adjoinTuple F fun i : Fin e => z i.succ) φ →
      absVal s < absVal (z 0 - φ))
    (p : MvPolynomial (Fin (e + 1)) (HahnSeries ℝ κ)) (hp : ∀ d, p.coeff d ∈ F) :
    absVal (MvPolynomial.eval (Function.update z 0 (z 0 + s)) p) =
      absVal (MvPolynomial.eval z p) := by
  classical
  set E := adjoinTuple F fun i : Fin e => z i.succ with hE
  -- The specialization `q(Y) = p(Y, z_{≥1})`, with coefficients in `E`.
  set q : Polynomial (HahnSeries ℝ κ) :=
    (MvPolynomial.finSuccEquiv (HahnSeries ℝ κ) e p).map
      (MvPolynomial.eval fun i : Fin e => z i.succ) with hq
  have hev : ∀ y, MvPolynomial.eval (Fin.cons y fun i : Fin e => z i.succ) p = q.eval y :=
    fun y => MvPolynomial.eval_eq_eval_mv_eval' _ _ _
  have hzs : Function.update z 0 (z 0 + s) = Fin.cons (z 0 + s) fun i : Fin e => z i.succ := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp [Fin.succ_ne_zero]
  have h0 : MvPolynomial.eval z p = q.eval (z 0) := by
    rw [← hev]
    conv_lhs => rw [← Fin.cons_self_tail z]
    rfl
  have hqE : ∀ n, q.coeff n ∈ E := fun n => by
    rw [hq, Polynomial.coeff_map]
    refine mvEval_mem_of_coeff_mem _ (fun d => ?_) (fun i => mem_adjoinTuple F _ i)
    rw [MvPolynomial.finSuccEquiv_coeff_coeff]
    exact le_adjoinTuple F _ (hp _)
  rw [hzs, hev, h0]
  by_cases hq0 : q = 0
  · rw [hq0, Polynomial.eval_zero, Polynomial.eval_zero]
  -- Split `q` over `Ω`.
  have hsplit := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := q))
  have hval : ∀ y, absVal (q.eval y) =
      absVal q.leadingCoeff * (q.roots.map fun r => absVal (y - r)).prod := fun y => by
    conv_lhs => rw [← hsplit]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod, map_mul,
      map_multiset_prod, Multiset.map_map, Multiset.map_map]
    congr 1
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun r _ => ?_)
    simp
  -- Every root of `q` is algebraic over `E`.
  obtain ⟨q', hq'⟩ := (Polynomial.mem_lifts _).1 ((Polynomial.lifts_iff_coeff_lifts
    (f := algebraMap E (HahnSeries ℝ κ)) q).2 fun n => ⟨⟨_, hqE n⟩, rfl⟩)
  have hq'0 : q' ≠ 0 := by
    rintro rfl
    exact hq0 (by rw [← hq', Polynomial.map_zero])
  rw [hval, hval]
  congr 1
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun r hr => ?_)
  have halg : IsAlgebraic E r := ⟨q', hq'0, by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hq']
    exact (Polynomial.mem_roots hq0).1 hr⟩
  rw [add_sub_right_comm]
  exact absVal.map_add_eq_of_lt_left (htol r halg)

end Singularity.Charts
