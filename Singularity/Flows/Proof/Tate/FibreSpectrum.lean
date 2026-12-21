/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Tate.FibreBasis
import Singularity.Flows.Proof.Tate.TaylorNewton

/-!
# The spectrum of the variable in a quotient of the Tate algebra

For the leaf route of Statement F (issue #1434, item R-W), let `E` be a complete ultrametric normed
field and `h` an element of the Tate algebra `E⟨X⟩` in one variable. This file shows that every
`μ` in the spectrum of the class of `X` in `E⟨X⟩ / (h)` lies in the closed unit disc and is a zero
of `h`. For `h = H - y` this says that `H` takes the value `y` at `μ`.

* `Singularity.Tate.isUnit_algebraMap_sub_tateX`: for `‖μ‖ > 1` the element `μ - X` is a unit of
  `E⟨X⟩`.
* `Singularity.Tate.exists_eq_eval_add_mul`: for `‖μ‖ ≤ 1` every `c` in `E⟨X⟩` is
  `c(μ) + (X - μ) K` with `K` in `E⟨X⟩`.
* `Singularity.Tate.norm_le_one_and_eval_eq_zero_of_mem_spectrum` and its form
  `Singularity.Tate.norm_le_one_and_eval_eq_of_mem_spectrum` for `h = H - y`.
* `Singularity.Tate.eval_compAlgHom`: for `x` in the closed unit polydisc, the value of `f ∘ τ` at
  `x` is the value of `f` at `τ(x)`.

## Proof

For `‖μ‖ > 1` the inverse of `μ - X` is the series with coefficient `μ^-(n+1)` at `X^n`, which is
restricted since `‖μ^-1‖ < 1`. For `‖μ‖ ≤ 1`, translate `c` by `μ`: the translate `c(X + μ)` lies
in `E⟨X⟩`, its constant term is its value at `0`, which is `c(μ)`, so it is `c(μ) + X d` with `d`
restricted. Translating back by `-μ` gives `c = c(μ) + (X - μ) d(X - μ)`. Now if `μ` is in the
spectrum, then `‖μ‖ ≤ 1` by the first point. If moreover `h(μ) ≠ 0`, write `h = h(μ) + (X - μ) K`.
Modulo `h` this gives `(μ - X) K = h(μ)`, so the class of `μ - X` has the inverse `h(μ)^-1 K`, a
contradiction.

The value of `f ∘ τ` at `x` is that of `f` at `τ(x)`: both sides are algebra maps in `f` that agree
on the variables and are bounded by the sup norm of `f`, so they agree on the dense polynomials.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by
Bhargav Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See
`NOTICE.md`.
-/

open MvPowerSeries

namespace Singularity.Tate

open Polydisc

variable {E : Type*} [NormedField E] [IsUltrametricDist E]

/-- For `‖μ‖ > 1` the element `μ - X` of `E⟨X⟩` is a unit, with inverse `∑ μ^-(n+1) X^n`. -/
theorem isUnit_algebraMap_sub_tateX {μ : E} (hμ : 1 < ‖μ‖) :
    IsUnit (algebraMap E (tateAlgebra E (Fin 1)) μ - tateX) := by
  have hμ0 : μ ≠ 0 := norm_pos_iff.1 (one_pos.trans hμ)
  obtain ⟨s, hs⟩ : ∃ s : MvPowerSeries (Fin 1) E, ∀ u, coeff u s = μ⁻¹ ^ (u 0 + 1) :=
    ⟨fun u => μ⁻¹ ^ (u 0 + 1), fun _ => rfl⟩
  have hq1 : ‖μ⁻¹‖ < 1 := by
    rw [norm_inv]
    exact inv_lt_one_of_one_lt₀ hμ
  have hsR : IsRestrictedSeries s := by
    refine isRestrictedSeries_iff.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hq1).eventually (gt_mem_nhds hε))
    refine (Set.Finite.preimage (f := fun u : Fin 1 →₀ ℕ => u 0) (fun u _ v _ huv => ?_)
      (Set.finite_Iio N)).subset fun u hu => ?_
    · have h := congrArg (Finsupp.single (0 : Fin 1)) huv
      simp only [single_zero_apply] at h
      exact h
    · rw [Set.mem_ofPred_eq, hs, norm_pow] at hu
      show u 0 < N
      by_contra h
      exact (hN (u 0 + 1) (by omega)).not_ge hu
  refine IsUnit.of_mul_eq_one ⟨s, hsR⟩ (Subtype.ext ?_)
  ext u
  obtain ⟨n, rfl⟩ : ∃ n, u = Finsupp.single 0 n := ⟨u 0, (single_zero_apply u).symm⟩
  simp only [Subalgebra.coe_mul, Subalgebra.coe_sub, Subalgebra.coe_algebraMap, coe_tateX,
    Subalgebra.coe_one, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
    sub_mul, map_sub, coeff_C_mul, X_def, coeff_monomial_mul, hs, coeff_one, Finsupp.single_le_iff,
    Finsupp.single_eq_same, ← Finsupp.single_tsub, Finsupp.single_eq_zero]
  cases n with
  | zero => simp [hμ0]
  | succ n =>
    rw [pow_succ' μ⁻¹ (n + 1), mul_inv_cancel_left₀ hμ0]
    simp

variable [CompleteSpace E]

/-- **Factor theorem.** For `‖μ‖ ≤ 1` every `c` in `E⟨X⟩` is `c(μ) + (X - μ) K` for some `K` in
`E⟨X⟩`. -/
theorem exists_eq_eval_add_mul (c : tateAlgebra E (Fin 1)) {μ : E} (hμ : ‖μ‖ ≤ 1) :
    ∃ K : tateAlgebra E (Fin 1),
      c = algebraMap E _ (eval (fun _ => μ) (c : MvPowerSeries (Fin 1) E)) +
        (tateX - algebraMap E _ μ) * K := by
  have hb : ∀ i : Fin 1, ‖(fun _ => μ : Fin 1 → E) i‖ ≤ 1 := fun _ => hμ
  have hb' := norm_neg_apply_le_one hb
  obtain ⟨d, hdR, hd⟩ := exists_eq_C_add_X_mul (translateAlgHom _ hb c).2
  -- the constant term of `c(X + μ)` is `c(μ)`
  have h0 : constantCoeff (translateAlgHom _ hb c : MvPowerSeries (Fin 1) E) =
      eval (fun _ => μ) (c : MvPowerSeries (Fin 1) E) := by
    rw [← eval_zero_point, eval_translateAlgHom (h := 0) hb (fun _ => by simp) c, add_zero]
  have hT : translateAlgHom _ hb c =
      algebraMap E _ (eval (fun _ => μ) (c : MvPowerSeries (Fin 1) E)) + tateX * ⟨d, hdR⟩ :=
    Subtype.ext (by rw [hd, h0]; simp [MvPowerSeries.algebraMap_apply, coe_tateX])
  -- translating back by `-μ` sends `X` to `X - μ`
  have hX : translateAlgHom _ hb' tateX = tateX - algebraMap E _ μ := by
    have h1 : (tateX : tateAlgebra E (Fin 1)) = coeAlgHom E _ (MvPolynomial.X 0) :=
      Subtype.ext (by rw [coe_coeAlgHom, MvPolynomial.coe_X, coe_tateX])
    refine Subtype.ext ?_
    rw [h1, translateAlgHom_coe, MvPolynomial.aeval_X, ← h1]
    simp [translate, sub_eq_add_neg, MvPowerSeries.algebraMap_apply, coe_tateX]
  refine ⟨translateAlgHom _ hb' ⟨d, hdR⟩, ?_⟩
  have hc : translateAlgHom _ hb' (translateAlgHom _ hb c) = c :=
    DFunLike.congr_fun (translateAlgHom_neg_comp hb) c
  rw [hT, map_add, map_mul, AlgHom.commutes, hX] at hc
  exact hc.symm

/-- **Spectrum of the variable.** Every `μ` in the spectrum of the class of `X` in `E⟨X⟩ / (h)`
satisfies `‖μ‖ ≤ 1` and `h(μ) = 0`. -/
theorem norm_le_one_and_eval_eq_zero_of_mem_spectrum {h : tateAlgebra E (Fin 1)} {μ : E}
    (hμ : μ ∈ spectrum E (Ideal.Quotient.mk (Ideal.span {h}) tateX)) :
    ‖μ‖ ≤ 1 ∧ eval (fun _ => μ) (h : MvPowerSeries (Fin 1) E) = 0 := by
  rw [spectrum.mem_iff, ← Ideal.Quotient.mk_algebraMap, ← map_sub] at hμ
  by_cases h1 : ‖μ‖ ≤ 1
  swap
  · exact (hμ ((isUnit_algebraMap_sub_tateX (not_le.1 h1)).map _)).elim
  refine ⟨h1, ?_⟩
  by_contra hne
  apply hμ
  obtain ⟨K, hK⟩ := exists_eq_eval_add_mul h h1
  obtain ⟨e, he⟩ : ∃ e, eval (fun _ => μ) (h : MvPowerSeries (Fin 1) E) = e := ⟨_, rfl⟩
  rw [he] at hK hne
  have hai : algebraMap E (tateAlgebra E (Fin 1)) e⁻¹ * algebraMap E _ e = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hne, map_one]
  have hab : Ideal.Quotient.mk (Ideal.span {h}) (algebraMap E _ μ - tateX) *
      Ideal.Quotient.mk _ (algebraMap E _ e⁻¹ * K) = 1 := by
    rw [← map_mul, ← map_one (Ideal.Quotient.mk (Ideal.span {h})), Ideal.Quotient.eq,
      Ideal.mem_span_singleton']
    refine ⟨-algebraMap E _ e⁻¹, ?_⟩
    rw [hK]
    linear_combination (-1 : tateAlgebra E (Fin 1)) * hai
  have hba : Ideal.Quotient.mk (Ideal.span {h}) (algebraMap E _ e⁻¹ * K) *
      Ideal.Quotient.mk _ (algebraMap E _ μ - tateX) = 1 := by
    rw [mul_comm (Ideal.Quotient.mk (Ideal.span {h}) (algebraMap E _ e⁻¹ * K))]
    exact hab
  exact ⟨⟨_, _, hab, hba⟩, rfl⟩

/-- **Fibre form.** Every `μ` in the spectrum of the class of `X` in `E⟨X⟩ / (H - y)` satisfies
`‖μ‖ ≤ 1` and `H(μ) = y`. -/
theorem norm_le_one_and_eval_eq_of_mem_spectrum {H : tateAlgebra E (Fin 1)} {y μ : E}
    (hμ : μ ∈ spectrum E (Ideal.Quotient.mk (Ideal.span {H - algebraMap E _ y}) tateX)) :
    ‖μ‖ ≤ 1 ∧ eval (fun _ => μ) (H : MvPowerSeries (Fin 1) E) = y := by
  obtain ⟨h1, h2⟩ := norm_le_one_and_eval_eq_zero_of_mem_spectrum hμ
  refine ⟨h1, ?_⟩
  have hev : ∀ f : tateAlgebra E (Fin 1),
      evalAlgHom (fun _ => μ) (fun _ => h1) f = eval (fun _ => μ) (f : MvPowerSeries (Fin 1) E) :=
    fun _ => rfl
  have h3 := map_sub (evalAlgHom (fun _ => μ) (fun _ => h1)) H (algebraMap E _ y)
  rw [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, hev, hev, h2] at h3
  exact (sub_eq_zero.1 h3.symm)

/-- **Value of a composition.** For `x` in the closed unit polydisc, `f ∘ τ` takes at `x` the
value of `f` at the point `τ(x)`. -/
theorem eval_compAlgHom {j : ℕ} {τ : Fin j → MvPowerSeries (Fin j) E} (hτ : IsAdmissibleSubst 1 τ)
    (hτR : ∀ m, IsRestrictedSeries (τ m)) {x : Fin j → E} (hx : ∀ i, ‖x i‖ ≤ 1)
    (f : tateAlgebra E (Fin j)) :
    eval x (compAlgHom hτ hτR f : MvPowerSeries (Fin j) E) = eval (fun m => eval x (τ m)) f := by
  have hy : ∀ m, ‖eval x (τ m)‖ ≤ 1 := fun m =>
    (norm_evalAlgHom_le x hx ⟨τ m, hτR m⟩).trans (supNorm_le zero_le_one (hτ m).1)
  -- both maps send `X_i` to `τ_i(x)`, so they agree on polynomials
  have hpoly : ((evalAlgHom x hx).comp (compAlgHom hτ hτR)).comp (coeAlgHom E _) =
      (evalAlgHom _ hy).comp (coeAlgHom E _) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    have hc : (compAlgHom hτ hτR (coeAlgHom E _ (MvPolynomial.X i)) :
        MvPowerSeries (Fin j) E) = τ i := by
      show comp NormedField.valuation τ (coeAlgHom E _ (MvPolynomial.X i) :
        MvPowerSeries (Fin j) E) = τ i
      rw [coe_coeAlgHom, comp_coe_valuation, MvPolynomial.aeval_X]
    show eval x (compAlgHom hτ hτR (coeAlgHom E _ (MvPolynomial.X i)) :
        MvPowerSeries (Fin j) E) = eval (fun m => eval x (τ m)) (coeAlgHom E _ (MvPolynomial.X i) :
        MvPowerSeries (Fin j) E)
    rw [hc, coe_coeAlgHom, eval_coe, MvPolynomial.eval_X]
  refine sub_eq_zero.1 (eq_zero_of_forall_coe (G := fun f => evalAlgHom x hx
    (compAlgHom hτ hτR f) - evalAlgHom _ hy f) (fun f g => ?_)
    (fun p => sub_eq_zero.2 (DFunLike.congr_fun hpoly p)) (fun f ε hε hf => ?_) f)
  · simp only [map_add]
    ring
  · rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · exact (norm_evalAlgHom_le x hx _).trans ((supNorm_compAlgHom_le hτ hτR f).trans
        (supNorm_le hε hf))
    · exact (norm_neg _).trans_le ((norm_evalAlgHom_le _ hy f).trans (supNorm_le hε hf))

end Singularity.Tate
