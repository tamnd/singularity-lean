/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3ToricChartData
import Singularity.Valuation.T3LogDerivationModule

/-!
# The toric chart adapted to a derivation

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box D7 of the plan for (UP_m) when the value group is not finitely generated. It proves the facts on the toric chart `R` of Proposition 7.5.27 that the proof of Theorem A11.1 uses (A9.7 and the links L4 and L5 of the note A11): the `R`-span of `D(R)` is finitely generated, the chart meets the hypotheses of Lemma A9.6 and Lemma A11.4, so `J_R(D) = Λ_D` for each derivation `D`, and in the chart adapted to `D'` the module `Λ_{D'}` is `0` or `x^δ R`. Then `J_R(D') = x^δ R` and `J_R(D'') = R` for `D'' = x^{-δ} D'`.

## Main results

* `Singularity.T3AdaptedChart.span_apply_chartRing_eq`, `Singularity.T3AdaptedChart.fg_span_apply_chartRing`: if `A' = k[σ]` with `σ` finite, the `R`-span of `D(R)` is the `R`-span of `D(σ)`, so it is finitely generated. This is the hypothesis of Lemma 6.7.3, part 2 (`Singularity.T3LogDerivationModule.apply_mem_logModule`).
* `Singularity.T3AdaptedChart.apply_mem_logModule_chart`: Lemma 6.7.3, part 2, in the chart: `D(f) ∈ J_R(D)` for each `f ∈ R`.
* `Singularity.T3AdaptedChart.logModule_eq_logLambda_chart`: Lemma A11.4 in the chart. If the monomials `ev(X^a)` are Laurent monomials in `ρ`, each `ρ_l` is a monomial `ev(X^a)`, and `t` is a constant plus a `k`-combination of monomials in `A'`, then `J_R(D) = Λ_D` for each derivation `D`.
* `Singularity.T3AdaptedChart.span_eq_bot_or_eq_span_monomial`: link L5, part 3, in the chart. Let `q_l` be finite `k`-combinations of monomials `ev(X^a)` with distinct values in each `q_l`, and let `W` contain the differences of the exponents that have a value `≥ 0`. Then the `R`-span of the `q_l` is `0` or `x^δ R` with `δ ∈ ℤ^m`. The proof uses Lemma 7.5.28 (`Singularity.T3ToricChart.exists_sum_eq_mul_unit`).
* `Singularity.T3AdaptedChart.logModule_eq_span_monomial`: A9.7, part 2, and the link L8. In the chart adapted to `D'`, `J_R(D') = 0` or `J_R(D') = x^δ R`, and in the second case `J_R(x^{-δ} D') = R`.
* `Singularity.T3AdaptedChart.exists_expansion_div`: Lemma 7.5.18 for the quotients of A9.7. If `f ∈ L_0[y]` has degree `< d_{n+2}`, then `f / ρ_l` is a finite `k`-combination of monomials `ev(X^a)` with distinct values.
* `Singularity.T3AdaptedChart.exists_adapted_chart`: the chart of A9.7 adapted to `D'` (link L4). From an admissible sequence and a derivation `D'` whose quotients `D'(ρ_l) / ρ_l` are finite sums of box monomials, the chart of `Singularity.T3ToricChartData.exists_isToricChartData` with `W` built from `D'` has `J_R(D) = Λ_D` for each `D`, and `J_R(D') = 0` or `J_R(D') = x^δ R`. The theorem also gives the cone basis `B` of Lemma 7.5.26, which `Singularity.T3ChartGoodRing.hasFreeValues_chartX_evOf` needs for the values of the parameters. `Singularity.T3AdaptedChart.exists_adapted_chart_of_lifts` is the same result when each numerator `D'(ρ_l)` is a polynomial in `L_0[y]` of degree `< d_{n+2}`.
* `Singularity.T3AdaptedChart.exists_adapted_chart_principal`: A9.7 and the links L4 to L8 at a level `i` with `d_i > C`. If `D' ≠ 0` raises the `y`-degree of the polynomials of `L_0[y]` by at most `C`, and `y` and the `u_i` form a `p`-basis of `E` over `k`, then the chart adapted to `D'` has `J_R(D) = Λ_D` for each `D`, `J_R(D') = x^δ R` (Lemma A11.5 excludes `0`) and `J_R(x^{-δ} D') = R`.

## The proof

For the finite generation, let `f = a / s ∈ R` with `a, s ∈ A'` and `v(s) = 1`. Then `D(f) = s^{-1} D(a) - (f s^{-1}) D(s)`, and `s^{-1} ∈ R`. For `a ∈ k[σ]` the Leibniz rule puts `D(a)` in the `R`-span of `D(σ)`.

For Lemma A11.4, the parameters `x_j = ev(X^{β_j})` are Laurent monomials in `ρ`, and each `ρ_l = ev(X^a) = x^{b(a)} z^{θ(a)}` by Proposition 7.5.27, part 3, with `z^{θ(a)}` a unit of `R`. These are the hypotheses (i) and (ii) of Lemma A9.6. Lemma 6.7.3, part 2, needs that `(t, x) R` is the maximal ideal, that the residue field is `k` (`Singularity.T3ToricChart.IsToricChartData.maximalIdeal_eq`) and the finite generation above.

For the level, let `D'` raise the `y`-degree by at most `C`, and let `d_i > C`. A numerator `D'(u_j)` has a degree `≤ C < d_{i+1}`, and a numerator `D'(Q_l)` with `l ≤ i` has a degree `≤ d_i + C < 2 d_i ≤ e_i d_i = d_{i+1}` (`T3AdmissibleSequence.two_le_idx`). So Lemma 7.5.18 expands each quotient `D'(ρ_l) / ρ_l`. For Lemma A11.5, `Q_1 = y + a` with `a ∈ L_0 ⊆ k(u)`, so `ρ` contains the `u_j` and `y - c` with `c ∈ k(u)`, and `Singularity.T3LogDerivationModule.logLambda_ne_bot` applies.

For link L5, part 3, let `a_0` be the exponent of least value among the exponents of `q_l` with a nonzero coefficient. The other exponents `a` have `w(a - a_0) > 0` and `a - a_0 ∈ W`, so Lemma 7.5.28 gives `q_l = c ev(X^{a_0}) u` with `u` a unit of `R`. For two such `q_l` and `q_{l'}`, the difference `d` of their least exponents, or `-d`, has a value `≥ 0` and lies in `W`, so its coordinates on the `β_j` are `≥ 0` and `ev(X^{±d}) ∈ R`. So the `q_l` are totally ordered by divisibility, and the span is generated by one of them (`Singularity.T3LogDerivationModule.span_range_eq_span_singleton_of_total`). Finally `ev(X^{a_0}) = x^{b(a_0)} z^{θ(a_0)}` with `z^{θ(a_0)}` a unit.

## The scope

* The derivation `D'` enters through the expansions of the quotients `D'(ρ_l) / ρ_l` as finite `k`-combinations of monomials `ev(X^a)` with distinct values (`exists_adapted_chart`). In the handbook these expansions come from Lemma 7.5.18 applied to the numerators `D'(X_j)` and `D'(Q_k)` (the set `Z` in the proof of A9.7). `exists_adapted_chart_of_lifts` proves them with Lemma 7.5.18 when each numerator is a polynomial in `L_0[y]` of degree `< d_{n+2}`; this degree bound is a hypothesis on `D'`. These inputs are not literature results. In `exists_adapted_chart_principal` the condition "the coefficients of `D'` have a `y`-degree at most `C`" of A9.7 enters in this form: `D'` maps each `f ∈ L_0[y]` to some `f' ∈ L_0[y]` with `deg f' ≤ deg f + C`. This holds for `D' = a_0 ∂_y + ∑ a_j u_j ∂_{u_j}` with `a_j ∈ L_0[y]` of degree `≤ C`, because `u_j ∂_{u_j}` maps `L_0` to `L_0`.
* As in `Singularity.T3ToricChartData`, Lemma 7.5.20 enters as the hypothesis that the coefficients lie in `L_0`, and the rank one of the valuation enters as an order embedding `θ` of the value group into the positive reals.
* `#print axioms` of the main results shows only `propext`, `Classical.choice` and `Quot.sound`.

## References

* The handbook, Volume 9, Section 6.7: Definition 6.7.2 and Lemma 6.7.3, parts 2 and 4 (Section 3.40 of Chapter 3).
* The handbook, Volume 9, Section 7.5: Proposition 7.5.27, part 3, and Lemma 7.5.28 (Proposition 3.47.5 and Lemma 3.47.6).
* The research notes on Target T3: A9.6, A9.7, and the note A11 (links L4, L5, L6 and L8, Lemma A11.4), and the blueprint L2 (box C7).
-/

open IsLocalRing Module

namespace Singularity

namespace T3AdaptedChart

open T3ToricChart T3LogDerivationModule

section FiniteGeneration

variable {k E : Type*} [Field k] [Field E] [Algebra k E]
  {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation E Γ₀} {A : Subalgebra k E}

/-- **The span of `D(R)`.** If `A' = k[σ]`, the `R`-span of `D(R)` is the `R`-span of `D(σ)`, for the chart ring `R` of `A'`. -/
theorem span_apply_chartRing_eq (D : Derivation k E E) {σ : Set E}
    (hσ : Algebra.adjoin k σ = A) :
    Submodule.span (chartRing v A) (Set.range fun f : chartRing v A => D f) =
      Submodule.span (chartRing v A) (D '' σ) := by
  subst hσ
  have hA : ∀ a ∈ Algebra.adjoin k σ,
      D a ∈ Submodule.span (chartRing v (Algebra.adjoin k σ)) (D '' σ) := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
    | algebraMap r => rw [D.map_algebraMap]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | mul x y hx' hy' hx hy =>
      rw [Derivation.leibniz]
      exact Submodule.add_mem _ (Submodule.smul_mem _ ⟨x, le_chartRing hx'⟩ hy)
        (Submodule.smul_mem _ ⟨y, le_chartRing hy'⟩ hx)
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨f, rfl⟩
    obtain ⟨a, ha, s, hs, hvs, hfs⟩ := mem_chartRing.mp f.2
    have hs0 : s ≠ 0 := fun h => by rw [h, map_zero] at hvs; exact zero_ne_one hvs
    have hsinv : s⁻¹ ∈ chartRing v (Algebra.adjoin k σ) :=
      mem_chartRing.mpr ⟨1, Subalgebra.one_mem _, s, hs, hvs, inv_mul_cancel₀ hs0⟩
    have hfsinv : (f : E) * s⁻¹ ∈ chartRing v (Algebra.adjoin k σ) :=
      Subalgebra.mul_mem _ f.2 hsinv
    have h1 : s * D (f : E) = D a - (f : E) * D s := by
      have h := congrArg D hfs
      rw [Derivation.leibniz] at h
      simp only [smul_eq_mul] at h
      linear_combination h
    have hD : D (f : E) = s⁻¹ * D a - ((f : E) * s⁻¹) * D s := by
      calc D (f : E) = s⁻¹ * (s * D (f : E)) := (inv_mul_cancel_left₀ hs0 _).symm
        _ = _ := by rw [h1]; ring
    show D (f : E) ∈ Submodule.span _ _
    rw [hD]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ ⟨s⁻¹, hsinv⟩ (hA a ha))
      (Submodule.smul_mem _ ⟨_, hfsinv⟩ (hA s hs))
  · rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    exact Submodule.subset_span ⟨⟨x, le_chartRing (Algebra.subset_adjoin hx)⟩, rfl⟩

/-- **The span of `D(R)` is finitely generated.** If `A'` is a `k`-algebra of finite type, the `R`-span of `D(R)` is finitely generated. This is the hypothesis of Lemma 6.7.3, part 2, of Volume 9 in `Singularity.T3LogDerivationModule.apply_mem_logModule`. -/
theorem fg_span_apply_chartRing (D : Derivation k E E) (hA : A.FG) :
    (Submodule.span (chartRing v A) (Set.range fun f : chartRing v A => D f)).FG := by
  obtain ⟨σ, hσ⟩ := hA
  rw [span_apply_chartRing_eq D hσ]
  exact Submodule.fg_def.mpr ⟨_, Set.Finite.image (⇑D) σ.finite_toSet, rfl⟩

end FiniteGeneration

section Chart

variable {k E : Type*} [Field k] [Field E] [Algebra k E]
  {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation E Γ₀}
  {ι κ σ M : Type*} [Fintype ι] [Fintype κ] [AddCommGroup M]
  {B : Basis (ι ⊕ κ) ℤ M} {ev : Multiplicative M →* Eˣ} {c : κ → k} {t : E}

/-- An integer power of an element `e` with `e, e⁻¹ ∈ R` lies in `R`. -/
theorem zpow_mem_of_inv_mem {R : Subalgebra k E} {e : E} (he : e ∈ R) (he' : e⁻¹ ∈ R) (n : ℤ) :
    e ^ n ∈ R := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast]
    exact pow_mem he m
  · rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact pow_mem he' m

omit [Fintype ι] in
/-- The factor `z^{θ(a)}` of a monomial and its inverse lie in `R`. -/
theorem prod_zpow_mem (a : M) :
    (∏ l, (chartZ B ev l) ^ (B.repr a (Sum.inr l))) ∈
        chartRing v (toricAlgebra k (chartX B ev) (chartZ B ev)) ∧
      (∏ l, (chartZ B ev l) ^ (B.repr a (Sum.inr l)))⁻¹ ∈
        chartRing v (toricAlgebra k (chartX B ev) (chartZ B ev)) := by
  have hz : ∀ l, chartZ B ev l ∈ chartRing v (toricAlgebra k (chartX B ev) (chartZ B ev)) ∧
      (chartZ B ev l)⁻¹ ∈ chartRing v (toricAlgebra k (chartX B ev) (chartZ B ev)) := by
    intro l
    have h := chartZ_mem k B ev l
    rw [Units.val_inv_eq_inv_val] at h
    exact ⟨le_chartRing h.1, le_chartRing h.2⟩
  refine ⟨prod_mem fun l _ => zpow_mem_of_inv_mem (hz l).1 (hz l).2 _, ?_⟩
  rw [← Finset.prod_inv_distrib]
  refine prod_mem fun l _ => ?_
  rw [← zpow_neg]
  exact zpow_mem_of_inv_mem (hz l).1 (hz l).2 _

omit [Fintype ι] [Fintype κ] in
theorem chartZ_ne_zero (l : κ) : chartZ B ev l ≠ 0 :=
  Units.ne_zero _

/-- **A monomial as `x^{b(a)}` times a unit.** Proposition 7.5.27, part 3, of Volume 9: `ev(X^a) = z^{θ(a)} x^{b(a)}`, as elements of `E`. -/
theorem ev_eq_prod_mul (a : M) :
    ((ev (Multiplicative.ofAdd a) : Eˣ) : E) =
      (∏ l, (chartZ B ev l) ^ (B.repr a (Sum.inr l))) *
        ∏ j, (chartX B ev j) ^ (B.repr a (Sum.inl j)) := by
  rw [ev_eq_prod B ev a, Units.val_mul, Units.coe_prod, Units.coe_prod, mul_comm]
  simp only [Units.val_zpow_eq_zpow_val]
  rfl

/-- **Lemma 6.7.3, part 2, in the chart.** For the chart ring `R` of a toric chart and each derivation `D`, `D(f) ∈ J_R(D)` for each `f ∈ R`. -/
theorem apply_mem_logModule_chart (h : IsToricChartData v (chartX B ev) (chartZ B ev) c t)
    (D : Derivation k E E) (f : chartRing v (toricAlgebra k (chartX B ev) (chartZ B ev))) :
    D f ∈ logModule (chartRing v (toricAlgebra k (chartX B ev) (chartZ B ev))) D
      (chartX B ev) t := by
  have := h.isLocalRing
  obtain ⟨hmax, hres⟩ := h.maximalIdeal_eq
  let xR : ι → chartRing v (toricAlgebra k (chartX B ev) (chartZ B ev)) :=
    fun j => ⟨chartX B ev j, le_chartRing (IsToricChartData.x_mem j)⟩
  let tR : chartRing v (toricAlgebra k (chartX B ev) (chartZ B ev)) :=
    ⟨t, le_chartRing h.mem_t⟩
  have hsub : Set.range h.params ⊆ insert tR (Set.range xR) := by
    rintro _ ⟨o, rfl⟩
    cases o with
    | none => exact Set.mem_insert _ _
    | some j => exact Or.inr ⟨j, rfl⟩
  have hle : Ideal.span (insert tR (Set.range xR)) ≤
      maximalIdeal (chartRing v (toricAlgebra k (chartX B ev) (chartZ B ev))) := by
    rw [Ideal.span_le]
    rintro _ (rfl | ⟨j, rfl⟩)
    · exact (mem_maximalIdeal_chartRing_iff h.le_one _).mpr h.lt_one_t
    · exact (mem_maximalIdeal_chartRing_iff h.le_one _).mpr (h.lt_one_x j)
  have key := apply_mem_logModule (chartRing v (toricAlgebra k (chartX B ev) (chartZ B ev))) D
    xR (fun j => Units.ne_zero _) tR
    (by rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]; exact hle)
    (fun f => by
      obtain ⟨c, hc⟩ := hres f
      exact ⟨c, Ideal.span_mono hsub (hmax ▸ hc)⟩)
    (fg_span_apply_chartRing D (IsToricChartData.fg_toricAlgebra _ _)) f
  exact key

/-- **Lemma A11.4 in the chart.** Let `R` be the chart ring of a toric chart and `ρ` a family of units of `E`. Assume that each monomial `ev(X^a)` is a Laurent monomial in `ρ`, that each `ρ_l` is a monomial `ev(X^a)`, and that `t - c_0` is a `k`-combination of monomials `ev(X^a)` in `A'`. Then `J_R(D) = Λ_D` for each derivation `D`. The hypotheses (i) and (ii) of Lemma A9.6 come from Proposition 7.5.27, part 3. -/
theorem logModule_eq_logLambda_chart (h : IsToricChartData v (chartX B ev) (chartZ B ev) c t)
    (D : Derivation k E E) (ρ : σ → Eˣ)
    (hev : ∀ a, ev a ∈ Subgroup.closure (Set.range ρ)) (hρ : ∀ l, ∃ a, ρ l = ev a) (c₀ : k)
    (ht : t - algebraMap k E c₀ ∈ Submodule.span k
      {μ : E | μ ∈ toricAlgebra k (chartX B ev) (chartZ B ev) ∧ ∃ a, ((ev a : Eˣ) : E) = μ}) :
    logModule (chartRing v (toricAlgebra k (chartX B ev) (chartZ B ev))) D (chartX B ev) t =
      logLambda (chartRing v (toricAlgebra k (chartX B ev) (chartZ B ev))) D ρ := by
  refine logModule_eq_logLambda (chartRing v (toricAlgebra k (chartX B ev) (chartZ B ev))) D
    (fun j => ev (Multiplicative.ofAdd (B (Sum.inl j)))) t ρ c₀
    (apply_mem_logModule_chart h D) (fun j => hev _) ?_ ?_
  · intro l
    obtain ⟨a, ha⟩ := hρ l
    have hZ := prod_zpow_mem (v := v) (B := B) (ev := ev) (k := k) (Multiplicative.toAdd a)
    refine ⟨∏ j, ev (Multiplicative.ofAdd (B (Sum.inl j))) ^ (B.repr (Multiplicative.toAdd a)
        (Sum.inl j)), ?_, ∏ l, ev (Multiplicative.ofAdd (B (Sum.inr l))) ^
        (B.repr (Multiplicative.toAdd a) (Sum.inr l)), ?_, ?_, ?_⟩
    · exact Subgroup.prod_mem _ fun j _ =>
        Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_range_self j)) _
    · rw [Units.coe_prod]
      simp only [Units.val_zpow_eq_zpow_val]
      exact hZ.1
    · rw [Units.val_inv_eq_inv_val, Units.coe_prod]
      simp only [Units.val_zpow_eq_zpow_val]
      exact hZ.2
    · rw [ha]
      exact ev_eq_prod B ev (Multiplicative.toAdd a)
  · refine Submodule.span_mono ?_ ht
    rintro μ ⟨hμ, a, rfl⟩
    exact ⟨le_chartRing hμ, ev a, hev a, rfl⟩

/-- **Link L5, part 3, in the chart.** Let `R` be the chart ring of a toric chart with a cone basis `B` for `W`. Let `q_l` be finite `k`-combinations of monomials `ev(X^a)`, with distinct values `w(a)` in each `q_l`. Assume that `W` contains each difference `a - b` of exponents that has `w(a - b) ≥ 0`. Then the `R`-span of the `q_l` is `0` or `x^δ R` with `δ ∈ ℤ^m`. -/
theorem span_eq_bot_or_eq_span_monomial [Nonempty σ] [Finite σ]
    (h : IsToricChartData v (chartX B ev) (chartZ B ev) c t) {w : M →ₗ[ℤ] ℝ} {r : κ → M}
    {W : Set M} (hB : IsConeBasis w r W B) (q : σ → E) (Exp : σ → Finset M) (cf : σ → M → k)
    (hq : ∀ l, q l = ∑ a ∈ Exp l, algebraMap k E (cf l a) * ((ev (Multiplicative.ofAdd a) : Eˣ) : E))
    (hinj : ∀ l, ∀ a ∈ Exp l, ∀ b ∈ Exp l, w a = w b → a = b)
    (hW : ∀ l l', ∀ a ∈ Exp l, ∀ b ∈ Exp l', 0 ≤ w (a - b) → a - b ∈ W) :
    Submodule.span (chartRing v (toricAlgebra k (chartX B ev) (chartZ B ev))) (Set.range q) = ⊥ ∨
      ∃ δ : ι → ℤ,
        Submodule.span (chartRing v (toricAlgebra k (chartX B ev) (chartZ B ev))) (Set.range q) =
          Submodule.span (chartRing v (toricAlgebra k (chartX B ev) (chartZ B ev)))
            {∏ j, (chartX B ev j) ^ δ j} := by
  classical
  have := h.isLocalRing
  set R := chartRing v (toricAlgebra k (chartX B ev) (chartZ B ev)) with hRdef
  have hxR : ∀ j, ∃ hj : ((ev (Multiplicative.ofAdd (B (Sum.inl j))) : Eˣ) : E) ∈ R,
      (⟨_, hj⟩ : R) ∈ maximalIdeal R := fun j =>
    ⟨le_chartRing (IsToricChartData.x_mem j),
      (mem_maximalIdeal_chartRing_iff h.le_one _).mpr (h.lt_one_x j)⟩
  have hzR : ∀ l, ((ev (Multiplicative.ofAdd (B (Sum.inr l))) : Eˣ) : E) ∈ R ∧
      (((ev (Multiplicative.ofAdd (B (Sum.inr l))))⁻¹ : Eˣ) : E) ∈ R := fun l =>
    ⟨le_chartRing (chartZ_mem k B ev l).1, le_chartRing (chartZ_mem k B ev l).2⟩
  -- Lemma 7.5.28: each nonzero `q_l` is `c ev(X^{a_0}) u` with `u` a unit.
  have hlead : ∀ l, q l ≠ 0 → ∃ a₀ ∈ Exp l,
      Submodule.span R {q l} = Submodule.span R {((ev (Multiplicative.ofAdd a₀) : Eˣ) : E)} := by
    intro l hl
    set S := (Exp l).filter fun a => cf l a ≠ 0 with hS
    have hsumS : q l = ∑ a ∈ S, algebraMap k E (cf l a) *
        ((ev (Multiplicative.ofAdd a) : Eˣ) : E) := by
      rw [hq l, hS, Finset.sum_filter_of_ne]
      intro a _ ha h0
      exact ha (by rw [h0, map_zero, zero_mul])
    have hSne : S.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h0
      exact hl (by rw [hsumS, h0, Finset.sum_empty])
    obtain ⟨a₀, ha₀S, hmin⟩ := S.exists_min_image (fun a => w a) hSne
    have ha₀ : a₀ ∈ Exp l := (Finset.mem_filter.mp ha₀S).1
    have hc : cf l a₀ ≠ 0 := (Finset.mem_filter.mp ha₀S).2
    have hdif : ∀ a ∈ S, a ≠ a₀ → (∀ j, 0 ≤ B.repr (a - a₀) (Sum.inl j)) ∧
        ∃ j, 0 < B.repr (a - a₀) (Sum.inl j) := by
      intro a haS hne
      have haE : a ∈ Exp l := (Finset.mem_filter.mp haS).1
      have hlt : w a₀ < w a :=
        lt_of_le_of_ne (hmin a haS) fun he => hne (hinj l a haE a₀ ha₀ he.symm)
      have hpos : 0 < w (a - a₀) := by rw [map_sub]; linarith
      have hmem := hW l l a haE a₀ ha₀ hpos.le
      exact ⟨hB.nonneg _ hmem, hB.exists_pos hmem hpos⟩
    obtain ⟨u, hu, hsum⟩ := exists_sum_eq_mul_unit R B ev hxR hzR S (cf l) ha₀S hc hdif
    refine ⟨a₀, ha₀, ?_⟩
    have hunit : IsUnit (algebraMap k R (cf l a₀) * u) :=
      ((IsUnit.mk0 _ hc).map (algebraMap k R)).mul hu
    rw [← Submodule.span_singleton_smul_eq hunit ((ev (Multiplicative.ofAdd a₀) : Eˣ) : E)]
    congr 2
    rw [hsumS, hsum]
    change _ = ((algebraMap k R (cf l a₀) * u : R) : E) * _
    rw [MulMemClass.coe_mul, Subalgebra.coe_algebraMap]
    ring
  choose a₀ ha₀ hspan using hlead
  -- The least monomials are totally ordered by divisibility.
  have hle : ∀ i j (hi : q i ≠ 0) (hj : q j ≠ 0), 0 ≤ w (a₀ i hi - a₀ j hj) →
      q i ∈ Submodule.span R {q j} := by
    intro i j hi hj hw
    have hmemW := hW i j _ (ha₀ i hi) _ (ha₀ j hj) hw
    have hR : ((ev (Multiplicative.ofAdd (a₀ i hi - a₀ j hj)) : Eˣ) : E) ∈ R :=
      ev_mem_of_nonneg R B ev (fun j => (hxR j).1) hzR (hB.nonneg _ hmemW)
    have hself : q i ∈ Submodule.span R {q i} := Submodule.mem_span_singleton_self _
    rw [hspan i hi] at hself
    rw [hspan j hj]
    refine (Submodule.span_singleton_le_iff_mem _ _).mpr ?_ hself
    refine Submodule.mem_span_singleton.mpr ⟨⟨_, hR⟩, ?_⟩
    change ((ev (Multiplicative.ofAdd (a₀ i hi - a₀ j hj)) : Eˣ) : E) *
      ((ev (Multiplicative.ofAdd (a₀ j hj)) : Eˣ) : E) = _
    rw [← Units.val_mul, ← map_mul, ← ofAdd_add, sub_add_cancel]
  have htot : ∀ i j, q i ∈ Submodule.span R {q j} ∨ q j ∈ Submodule.span R {q i} := by
    intro i j
    by_cases hi : q i = 0
    · exact Or.inl (by rw [hi]; exact Submodule.zero_mem _)
    by_cases hj : q j = 0
    · exact Or.inr (by rw [hj]; exact Submodule.zero_mem _)
    rcases le_total 0 (w (a₀ i hi - a₀ j hj)) with hw | hw
    · exact Or.inl (hle i j hi hj hw)
    · refine Or.inr (hle j i hj hi ?_)
      rw [map_sub] at hw ⊢
      linarith
  obtain ⟨i, hi⟩ := span_range_eq_span_singleton_of_total R q htot
  by_cases h0 : q i = 0
  · left
    rw [hi, h0]
    exact Submodule.span_singleton_eq_bot.mpr rfl
  right
  refine ⟨fun j => B.repr (a₀ i h0) (Sum.inl j), ?_⟩
  rw [hi, hspan i h0, ev_eq_prod_mul (B := B) (ev := ev)]
  obtain ⟨hZ, hZinv⟩ := prod_zpow_mem (v := v) (B := B) (ev := ev) (k := k) (a₀ i h0)
  have hZ0 : (∏ l, (chartZ B ev l) ^ (B.repr (a₀ i h0) (Sum.inr l))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun l _ => zpow_ne_zero _ (chartZ_ne_zero l)
  have hunit : IsUnit (⟨_, hZ⟩ : R) :=
    isUnit_iff_exists_inv.mpr ⟨⟨_, hZinv⟩, Subtype.ext (mul_inv_cancel₀ hZ0)⟩
  exact Submodule.span_singleton_smul_eq hunit _

/-- **A9.7, part 2, and link L8.** In the chart of `span_eq_bot_or_eq_span_monomial`, with `q_l = D'(ρ_l) / ρ_l`, the module `J_R(D')` is `0` or `x^δ R`, and in the second case `J_R(x^{-δ} D') = R`. -/
theorem logModule_eq_span_monomial [Nonempty σ] [Finite σ]
    (h : IsToricChartData v (chartX B ev) (chartZ B ev) c t) {w : M →ₗ[ℤ] ℝ} {r : κ → M}
    {W : Set M} (hB : IsConeBasis w r W B) (D : Derivation k E E) (ρ : σ → Eˣ)
    (hev : ∀ a, ev a ∈ Subgroup.closure (Set.range ρ)) (hρ : ∀ l, ∃ a, ρ l = ev a) (c₀ : k)
    (ht : t - algebraMap k E c₀ ∈ Submodule.span k
      {μ : E | μ ∈ toricAlgebra k (chartX B ev) (chartZ B ev) ∧ ∃ a, ((ev a : Eˣ) : E) = μ})
    (Exp : σ → Finset M) (cf : σ → M → k)
    (hq : ∀ l, D (ρ l) / (ρ l : E) =
      ∑ a ∈ Exp l, algebraMap k E (cf l a) * ((ev (Multiplicative.ofAdd a) : Eˣ) : E))
    (hinj : ∀ l, ∀ a ∈ Exp l, ∀ b ∈ Exp l, w a = w b → a = b)
    (hW : ∀ l l', ∀ a ∈ Exp l, ∀ b ∈ Exp l', 0 ≤ w (a - b) → a - b ∈ W) :
    logModule (chartRing v (toricAlgebra k (chartX B ev) (chartZ B ev))) D (chartX B ev) t = ⊥ ∨
      ∃ δ : ι → ℤ,
        logModule (chartRing v (toricAlgebra k (chartX B ev) (chartZ B ev))) D (chartX B ev) t =
          Submodule.span (chartRing v (toricAlgebra k (chartX B ev) (chartZ B ev)))
            {∏ j, (chartX B ev j) ^ δ j} ∧
        logModule (chartRing v (toricAlgebra k (chartX B ev) (chartZ B ev)))
            ((∏ j, (chartX B ev j) ^ δ j)⁻¹ • D) (chartX B ev) t =
          Submodule.span (chartRing v (toricAlgebra k (chartX B ev) (chartZ B ev))) {1} := by
  rw [logModule_eq_logLambda_chart h D ρ hev hρ c₀ ht]
  rcases span_eq_bot_or_eq_span_monomial h hB (fun l => D (ρ l) / (ρ l : E)) Exp cf hq hinj hW
    with h0 | ⟨δ, hδ⟩
  · exact Or.inl h0
  refine Or.inr ⟨δ, hδ, ?_⟩
  have hX0 : (∏ j, (chartX B ev j) ^ δ j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero _ (Units.ne_zero _)
  refine logModule_inv_smul_eq _ D _ t _ hX0 ?_
  rw [logModule_eq_logLambda_chart h D ρ hev hρ c₀ ht]
  exact hδ

end Chart

section Adapted

open Polynomial T3AdmissibleSequence T3ToricChartData

variable {K k : Type*} [Field K] [Field k] [Algebra k K]
  {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {ν : Valuation K[X] Γ₀}
  {E : Type*} [Field E] [Algebra K[X] E] [Algebra k E] [IsScalarTower k K[X] E]
  {v : Valuation E Γ₀}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {u : Multiplicative (ι → ℤ) →* Kˣ}

/-- **The chart adapted to `D'`.** A9.7 and the links L4 and L5 of the note A11, with Proposition 7.5.27 of Volume 9. Take the data of `Singularity.T3ToricChartData.exists_isToricChartData` and a derivation `D'` of `E` over `k`. Assume that each quotient `D'(ρ_l) / ρ_l`, for `ρ = g = (u_1, ..., u_m, Q_0, ..., Q_n)`, is a finite `k`-combination of monomials `ev(X^a)` with distinct values. Build the chart with the set `W_0` of the differences of these exponents that have a value `≥ 0`. Then the chart ring `R` has `J_R(D) = Λ_D` for each derivation `D` (Lemma A11.4), and `J_R(D')` is `0` or `x^δ R`, with `J_R(x^{-δ} D') = R` in the second case. -/
theorem exists_adapted_chart {θ : Γ₀ →*₀ NNReal} (hθ : StrictMono θ) (hrf : IsRF ν k)
    (hu : IsMonomialBasis ν u) (hv : ∀ f, v (algebraMap K[X] E f) = ν f) {n : ℕ}
    {Q : ℕ → K[X]} (hQ : IsAdmissible ν Q (n + 1)) {g : ι ⊕ Fin (n + 1) → Eˣ}
    (hgu : ∀ i, (g (Sum.inl i) : E) =
      algebraMap K[X] E (C (u (Multiplicative.ofAdd (Pi.single i 1)) : K)))
    (hgQ : ∀ j : Fin (n + 1), (g (Sum.inr j) : E) = algebraMap K[X] E (Q j))
    {ψ : K[X]} (hψ : ψ.Monic) (hψd : ψ.natDegree = deg ν Q (n + 1))
    (hψv : ν ψ < ν (Q n ^ idx ν Q n)) (L : Subalgebra k K)
    (hLspan : ∀ x ∈ L, x ∈ Submodule.span k (Set.range fun b => (u b : K)))
    (huL : ∀ b, (u b : K) ∈ L) (hQL : ∀ j < n + 1, Q j ∈ liftsRing L.toSubring.subtype)
    (hψL : ψ ∈ liftsRing L.toSubring.subtype) (D' : Derivation k E E)
    (Exp : ι ⊕ Fin (n + 1) → Finset (ι ⊕ Fin (n + 1) → ℤ))
    (cf : ι ⊕ Fin (n + 1) → (ι ⊕ Fin (n + 1) → ℤ) → k)
    (hq : ∀ l, D' (g l : E) / (g l : E) =
      ∑ a ∈ Exp l, algebraMap k E (cf l a) * ((evOf g (Multiplicative.ofAdd a) : Eˣ) : E))
    (hinj : ∀ l, ∀ a ∈ Exp l, ∀ b ∈ Exp l,
      dataWeight θ v g a = dataWeight θ v g b → a = b) :
    ∃ (mexp : Fin (n + 1) → ι ⊕ Fin (n + 1) → ℤ) (c : Fin (n + 1) → k)
      (B : Basis (Fin (finrank ℤ (LinearMap.range (dataWeight θ v g))) ⊕ Fin (n + 1)) ℤ
        (ι ⊕ Fin (n + 1) → ℤ)),
      (∀ l, v (evOf g (Multiplicative.ofAdd (mexp l)) : E) = ν (Q l ^ idx ν Q l)) ∧
      IsToricChartData v (chartX B (evOf g)) (chartZ B (evOf g)) c
        (algebraMap K[X] E ψ / (evOf g (Multiplicative.ofAdd (mexp (Fin.last n))) : E)) ∧
      (∃ W : Set (ι ⊕ Fin (n + 1) → ℤ),
        IsConeBasis (dataWeight θ v g) (relVec (fun l => idx ν Q l) mexp) W B) ∧
      (∀ D : Derivation k E E,
        logModule (chartRing v (toricAlgebra k (chartX B (evOf g)) (chartZ B (evOf g)))) D
            (chartX B (evOf g))
            (algebraMap K[X] E ψ / (evOf g (Multiplicative.ofAdd (mexp (Fin.last n))) : E)) =
          logLambda (chartRing v (toricAlgebra k (chartX B (evOf g)) (chartZ B (evOf g)))) D g) ∧
      (logModule (chartRing v (toricAlgebra k (chartX B (evOf g)) (chartZ B (evOf g)))) D'
            (chartX B (evOf g))
            (algebraMap K[X] E ψ / (evOf g (Multiplicative.ofAdd (mexp (Fin.last n))) : E)) = ⊥ ∨
        ∃ δ : Fin (finrank ℤ (LinearMap.range (dataWeight θ v g))) → ℤ,
          logModule (chartRing v (toricAlgebra k (chartX B (evOf g)) (chartZ B (evOf g)))) D'
              (chartX B (evOf g))
              (algebraMap K[X] E ψ / (evOf g (Multiplicative.ofAdd (mexp (Fin.last n))) : E)) =
            Submodule.span (chartRing v (toricAlgebra k (chartX B (evOf g)) (chartZ B (evOf g))))
              {∏ j, (chartX B (evOf g) j) ^ δ j} ∧
          logModule (chartRing v (toricAlgebra k (chartX B (evOf g)) (chartZ B (evOf g))))
              ((∏ j, (chartX B (evOf g) j) ^ δ j)⁻¹ • D') (chartX B (evOf g))
              (algebraMap K[X] E ψ / (evOf g (Multiplicative.ofAdd (mexp (Fin.last n))) : E)) =
            Submodule.span (chartRing v (toricAlgebra k (chartX B (evOf g)) (chartZ B (evOf g))))
              {1}) := by
  classical
  set allExp := Finset.univ.biUnion Exp with hall
  set W₀ := ((allExp ×ˢ allExp).image fun p => p.1 - p.2).filter
    fun a => 0 ≤ dataWeight θ v g a with hW₀def
  have hW₀ : ∀ a ∈ W₀, 0 ≤ dataWeight θ v g a := fun a ha => (Finset.mem_filter.mp ha).2
  obtain ⟨mexp, c, W, B, hW, hvM, hB, h, ht, -⟩ := exists_isToricChartData hθ hrf hu hv hQ hgu
    hgQ hψ hψd hψv L hLspan huL hQL hψL W₀ hW₀
  have hev : ∀ a, evOf g a ∈ Subgroup.closure (Set.range g) := evOf_mem_closure g
  have hρ : ∀ l, ∃ a, g l = evOf g a := fun l => ⟨_, (evOf_single g l).symm⟩
  have hWc : ∀ l l', ∀ a ∈ Exp l, ∀ b ∈ Exp l', 0 ≤ dataWeight θ v g (a - b) →
      a - b ∈ (W : Set (ι ⊕ Fin (n + 1) → ℤ)) := by
    intro l l' a ha b hb hab
    refine Finset.mem_coe.mpr (hW (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(a, b),
      Finset.mem_product.mpr ⟨Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _, ha⟩,
        Finset.mem_biUnion.mpr ⟨l', Finset.mem_univ _, hb⟩⟩, rfl⟩, hab⟩))
  have : Nonempty (ι ⊕ Fin (n + 1)) := ⟨Sum.inr 0⟩
  exact ⟨mexp, c, B, hvM, h, ⟨_, hB⟩, fun D => logModule_eq_logLambda_chart h D g hev hρ _ ht,
    logModule_eq_span_monomial h hB D' g hev hρ _ ht Exp cf hq hinj hWc⟩

/-- **The expansion of a quotient.** Lemma 7.5.18 of Volume 9 (Lemma 3.47.2) for the quotients of A9.7. If `f ∈ L_0[y]` has degree `< d_{n+2}`, then `f / ρ_l` is a finite `k`-combination of monomials `ev(X^a)` with distinct values. Here `f` stands for a numerator `D'(ρ_l)`. -/
theorem exists_expansion_div {θ : Γ₀ →*₀ NNReal} (hθ : StrictMono θ) (hrf : IsRF ν k)
    (hu : IsMonomialBasis ν u) (hv : ∀ f, v (algebraMap K[X] E f) = ν f) {n : ℕ}
    {Q : ℕ → K[X]} (hQ : IsAdmissible ν Q (n + 1)) {g : ι ⊕ Fin (n + 1) → Eˣ}
    (hgu : ∀ i, (g (Sum.inl i) : E) =
      algebraMap K[X] E (C (u (Multiplicative.ofAdd (Pi.single i 1)) : K)))
    (hgQ : ∀ j : Fin (n + 1), (g (Sum.inr j) : E) = algebraMap K[X] E (Q j))
    (L : Subalgebra k K) (hLspan : ∀ x ∈ L, x ∈ Submodule.span k (Set.range fun b => (u b : K)))
    (hQL : ∀ j < n + 1, Q j ∈ liftsRing L.toSubring.subtype) {f : K[X]}
    (hf : f.natDegree < deg ν Q (n + 1)) (hfL : f ∈ liftsRing L.toSubring.subtype)
    (l : ι ⊕ Fin (n + 1)) :
    ∃ (Exp : Finset (ι ⊕ Fin (n + 1) → ℤ)) (cf : (ι ⊕ Fin (n + 1) → ℤ) → k),
      algebraMap K[X] E f / (g l : E) =
        ∑ a ∈ Exp, algebraMap k E (cf a) * ((evOf g (Multiplicative.ofAdd a) : Eˣ) : E) ∧
      ∀ a ∈ Exp, ∀ b ∈ Exp, dataWeight θ v g a = dataWeight θ v g b → a = b := by
  classical
  have hspan : ∀ β ∈ box ν Q (n + 1),
      expCoeff ν Q (n + 1) f β ∈ Submodule.span k (Set.range fun b => (u b : K)) :=
    fun β hβ => hLspan _ (expCoeff_mem hQ L.toSubring hQL hf hfL β hβ)
  obtain ⟨s, c', hs, hsum, hterm, hdist, -⟩ := exists_monomial_expansion hrf hu hQ hf hspan
  have hval : ∀ p ∈ s, v (evOf g (Multiplicative.ofAdd (boxExp (n := n + 1) p.2 p.1)) : E) =
      ν (C (u p.2 : K)) * gpow ν Q p.1 := by
    intro p hp
    rw [ev_boxExp hgu hgQ _ _ le_rfl, hv, ← hterm p hp, C_mul, mul_assoc,
      map_mul ν (C (algebraMap k K (c' p))), hrf.map_algebraMap _ (hs p hp).1, one_mul]
  have hinjF : Set.InjOn (fun p : (Fin (n + 1) → ℕ) × Multiplicative (ι → ℤ) =>
      boxExp (n := n + 1) p.2 p.1 - Pi.single l 1) s := by
    intro p hp p' hp' h
    have h' : boxExp (n := n + 1) p.2 p.1 = boxExp p'.2 p'.1 := sub_left_injective h
    apply hdist p hp p' hp'
    rw [← hval p hp, ← hval p' hp', h']
  refine ⟨s.image fun p => boxExp (n := n + 1) p.2 p.1 - Pi.single l 1,
    fun a => c' (Function.invFunOn (fun p : (Fin (n + 1) → ℕ) × Multiplicative (ι → ℤ) =>
      boxExp (n := n + 1) p.2 p.1 - Pi.single l 1) s a), ?_, ?_⟩
  · rw [Finset.sum_image hinjF, hsum, map_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun p hp => ?_
    beta_reduce
    rw [hinjF.leftInvOn_invFunOn hp, evOf_sub, evOf_single, Units.val_div_eq_div_val,
      ev_boxExp hgu hgQ _ _ le_rfl, C_mul]
    simp only [map_mul]
    rw [← algebraMap_k_eq]
    ring
  · intro a ha b hb hab
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨p', hp', rfl⟩ := Finset.mem_image.mp hb
    have h1 : dataWeight θ v g (boxExp (n := n + 1) p.2 p.1) =
        dataWeight θ v g (boxExp (n := n + 1) p'.2 p'.1) := by
      rw [map_sub, map_sub] at hab
      linarith
    have h2 := (dataWeight_sub_eq_zero_iff hθ g (boxExp (n := n + 1) p.2 p.1)
      (boxExp (n := n + 1) p'.2 p'.1)).1 (by rw [map_sub, h1, sub_self])
    rw [hdist p hp p' hp' (by rw [← hval p hp, ← hval p' hp', h2])]

/-- **The chart adapted to `D'`, for polynomial numerators.** `exists_adapted_chart` when each numerator `D'(ρ_l)` is the image of a polynomial `f_l ∈ L_0[y]` of degree `< d_{n+2}`. The expansions come from Lemma 7.5.18 (`exists_expansion_div`). -/
theorem exists_adapted_chart_of_lifts {θ : Γ₀ →*₀ NNReal} (hθ : StrictMono θ) (hrf : IsRF ν k)
    (hu : IsMonomialBasis ν u) (hv : ∀ f, v (algebraMap K[X] E f) = ν f) {n : ℕ}
    {Q : ℕ → K[X]} (hQ : IsAdmissible ν Q (n + 1)) {g : ι ⊕ Fin (n + 1) → Eˣ}
    (hgu : ∀ i, (g (Sum.inl i) : E) =
      algebraMap K[X] E (C (u (Multiplicative.ofAdd (Pi.single i 1)) : K)))
    (hgQ : ∀ j : Fin (n + 1), (g (Sum.inr j) : E) = algebraMap K[X] E (Q j))
    {ψ : K[X]} (hψ : ψ.Monic) (hψd : ψ.natDegree = deg ν Q (n + 1))
    (hψv : ν ψ < ν (Q n ^ idx ν Q n)) (L : Subalgebra k K)
    (hLspan : ∀ x ∈ L, x ∈ Submodule.span k (Set.range fun b => (u b : K)))
    (huL : ∀ b, (u b : K) ∈ L) (hQL : ∀ j < n + 1, Q j ∈ liftsRing L.toSubring.subtype)
    (hψL : ψ ∈ liftsRing L.toSubring.subtype) (D' : Derivation k E E)
    (hD' : ∀ l, ∃ f : K[X], f.natDegree < deg ν Q (n + 1) ∧
      f ∈ liftsRing L.toSubring.subtype ∧ D' (g l : E) = algebraMap K[X] E f) :
    ∃ (mexp : Fin (n + 1) → ι ⊕ Fin (n + 1) → ℤ) (c : Fin (n + 1) → k)
      (B : Basis (Fin (finrank ℤ (LinearMap.range (dataWeight θ v g))) ⊕ Fin (n + 1)) ℤ
        (ι ⊕ Fin (n + 1) → ℤ)),
      (∀ l, v (evOf g (Multiplicative.ofAdd (mexp l)) : E) = ν (Q l ^ idx ν Q l)) ∧
      IsToricChartData v (chartX B (evOf g)) (chartZ B (evOf g)) c
        (algebraMap K[X] E ψ / (evOf g (Multiplicative.ofAdd (mexp (Fin.last n))) : E)) ∧
      (∃ W : Set (ι ⊕ Fin (n + 1) → ℤ),
        IsConeBasis (dataWeight θ v g) (relVec (fun l => idx ν Q l) mexp) W B) ∧
      (∀ D : Derivation k E E,
        logModule (chartRing v (toricAlgebra k (chartX B (evOf g)) (chartZ B (evOf g)))) D
            (chartX B (evOf g))
            (algebraMap K[X] E ψ / (evOf g (Multiplicative.ofAdd (mexp (Fin.last n))) : E)) =
          logLambda (chartRing v (toricAlgebra k (chartX B (evOf g)) (chartZ B (evOf g)))) D g) ∧
      (logModule (chartRing v (toricAlgebra k (chartX B (evOf g)) (chartZ B (evOf g)))) D'
            (chartX B (evOf g))
            (algebraMap K[X] E ψ / (evOf g (Multiplicative.ofAdd (mexp (Fin.last n))) : E)) = ⊥ ∨
        ∃ δ : Fin (finrank ℤ (LinearMap.range (dataWeight θ v g))) → ℤ,
          logModule (chartRing v (toricAlgebra k (chartX B (evOf g)) (chartZ B (evOf g)))) D'
              (chartX B (evOf g))
              (algebraMap K[X] E ψ / (evOf g (Multiplicative.ofAdd (mexp (Fin.last n))) : E)) =
            Submodule.span (chartRing v (toricAlgebra k (chartX B (evOf g)) (chartZ B (evOf g))))
              {∏ j, (chartX B (evOf g) j) ^ δ j} ∧
          logModule (chartRing v (toricAlgebra k (chartX B (evOf g)) (chartZ B (evOf g))))
              ((∏ j, (chartX B (evOf g) j) ^ δ j)⁻¹ • D') (chartX B (evOf g))
              (algebraMap K[X] E ψ / (evOf g (Multiplicative.ofAdd (mexp (Fin.last n))) : E)) =
            Submodule.span (chartRing v (toricAlgebra k (chartX B (evOf g)) (chartZ B (evOf g))))
              {1}) := by
  choose f hfd hfL hf using hD'
  have hexp := fun l => exists_expansion_div (θ := θ) (v := v) hθ hrf hu hv hQ hgu hgQ L hLspan
    hQL (hfd l) (hfL l) l
  choose Exp cf hq hinj using hexp
  refine exists_adapted_chart hθ hrf hu hv hQ hgu hgQ hψ hψd hψv L hLspan huL hQL hψL D' Exp cf
    (fun l => ?_) hinj
  rw [hf l]
  exact hq l

/-- The image of an element of `L_0` lies in the field `k(X)` generated by the images of the monomials `u_i`. -/
theorem map_C_mem_adjoin {n : ℕ} {g : ι ⊕ Fin (n + 1) → Eˣ}
    (hgu : ∀ i, (g (Sum.inl i) : E) =
      algebraMap K[X] E (C (u (Multiplicative.ofAdd (Pi.single i 1)) : K)))
    (L : Subalgebra k K) (hLspan : ∀ x ∈ L, x ∈ Submodule.span k (Set.range fun b => (u b : K)))
    {a : K} (ha : a ∈ L) :
    algebraMap K[X] E (C a) ∈
      IntermediateField.adjoin k (Set.range fun i => (g (Sum.inl i) : E)) := by
  classical
  set S := IntermediateField.adjoin k (Set.range fun i => (g (Sum.inl i) : E)) with hS
  set f : K →+* E := (algebraMap K[X] E).comp C with hf
  have hz : ∀ x ∈ S, ∀ z : ℤ, x ^ z ∈ S := by
    intro x hx z
    rcases Int.eq_nat_or_neg z with ⟨m, rfl | rfl⟩
    · rw [zpow_natCast]
      exact pow_mem hx m
    · rw [zpow_neg, zpow_natCast]
      exact inv_mem (pow_mem hx m)
  have hu : ∀ b, f (u b : K) ∈ S := by
    intro b
    rw [eq_prod_zpow b, map_prod, Units.coe_prod, map_prod]
    refine prod_mem fun i _ => ?_
    rw [map_zpow, Units.val_zpow_eq_zpow_val, map_zpow₀]
    refine hz _ (IntermediateField.subset_adjoin k _ ⟨i, ?_⟩) _
    show (g (Sum.inl i) : E) = f _
    rw [hgu i]
    rfl
  change f a ∈ S
  have hspan := hLspan a ha
  clear ha
  induction hspan using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, rfl⟩ := hx
    exact hu b
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx =>
    rw [Algebra.smul_def, map_mul]
    refine mul_mem ?_ hx
    have h1 : f (algebraMap k K r) = algebraMap k E r := (algebraMap_k_eq (K := K) r).symm
    rw [h1]
    exact IntermediateField.algebraMap_mem _ r

/-- **The chart adapted to `D'`, with `J` principal.** A9.7 and the links L4 to L8 of the note A11, with Proposition 7.5.27 of Volume 9. Let `Q 0, ..., Q n` be admissible with coefficients in `L_0`, and let `ψ ∈ L_0[y]` be as in `Singularity.T3ToricChartData.exists_isToricChartData` (in the handbook, the chart is at the level `i = n + 1`, with `ψ = Q_{i+1}`). Let `D' ≠ 0` be a derivation of `E` over `k` whose coefficients have a `y`-degree at most `C`, in this form: `D'` maps each `f ∈ L_0[y]` to a polynomial `f' ∈ L_0[y]` with `deg f' ≤ deg f + C`. Assume that the level is high: `d_i > C` (`C < deg ν Q n`). Let `p` be the characteristic of `E`, and let the `p`-basis of `E` over `k` consist of `y` and the monomials `u_i` (in the handbook, `ζ = (T, X)`).

Then there is a toric chart `R` of Proposition 7.5.27 (link L4) with `J_R(D) = Λ_D` for each derivation `D` (Lemma A11.4, link L6), and there is `δ ∈ ℤ^m` with `J_R(D') = x^δ R` (links L5 and L7, Lemma A11.5) and `J_R(x^{-δ} D') = R` (link L8). -/
theorem exists_adapted_chart_principal {θ : Γ₀ →*₀ NNReal} (hθ : StrictMono θ)
    (hrf : IsRF ν k) (hu : IsMonomialBasis ν u) (hv : ∀ f, v (algebraMap K[X] E f) = ν f)
    {n : ℕ} {Q : ℕ → K[X]} (hQ : IsAdmissible ν Q (n + 1)) {g : ι ⊕ Fin (n + 1) → Eˣ}
    (hgu : ∀ i, (g (Sum.inl i) : E) =
      algebraMap K[X] E (C (u (Multiplicative.ofAdd (Pi.single i 1)) : K)))
    (hgQ : ∀ j : Fin (n + 1), (g (Sum.inr j) : E) = algebraMap K[X] E (Q j))
    {ψ : K[X]} (hψ : ψ.Monic) (hψd : ψ.natDegree = deg ν Q (n + 1))
    (hψv : ν ψ < ν (Q n ^ idx ν Q n)) (L : Subalgebra k K)
    (hLspan : ∀ x ∈ L, x ∈ Submodule.span k (Set.range fun b => (u b : K)))
    (huL : ∀ b, (u b : K) ∈ L) (hQL : ∀ j < n + 1, Q j ∈ liftsRing L.toSubring.subtype)
    (hψL : ψ ∈ liftsRing L.toSubring.subtype) (D' : Derivation k E E) (hD'0 : D' ≠ 0)
    (C₀ : ℕ) (hD'C : ∀ f ∈ liftsRing L.toSubring.subtype, ∃ f' ∈ liftsRing L.toSubring.subtype,
      f'.natDegree ≤ f.natDegree + C₀ ∧ D' (algebraMap K[X] E f) = algebraMap K[X] E f')
    (hlevel : C₀ < deg ν Q n) {p : ℕ} [CharP E p] {P : Finset E}
    (hP : Singularity.Algebra.IsPBasis k p P)
    (hPX : ∀ b ∈ P, b = algebraMap K[X] E X ∨ ∃ i, b = (g (Sum.inl i) : E)) :
    ∃ (mexp : Fin (n + 1) → ι ⊕ Fin (n + 1) → ℤ) (c : Fin (n + 1) → k)
      (B : Basis (Fin (finrank ℤ (LinearMap.range (dataWeight θ v g))) ⊕ Fin (n + 1)) ℤ
        (ι ⊕ Fin (n + 1) → ℤ))
      (δ : Fin (finrank ℤ (LinearMap.range (dataWeight θ v g))) → ℤ),
      (∀ l, v (evOf g (Multiplicative.ofAdd (mexp l)) : E) = ν (Q l ^ idx ν Q l)) ∧
      IsToricChartData v (chartX B (evOf g)) (chartZ B (evOf g)) c
        (algebraMap K[X] E ψ / (evOf g (Multiplicative.ofAdd (mexp (Fin.last n))) : E)) ∧
      (∃ W : Set (ι ⊕ Fin (n + 1) → ℤ),
        IsConeBasis (dataWeight θ v g) (relVec (fun l => idx ν Q l) mexp) W B) ∧
      (∀ D : Derivation k E E,
        logModule (chartRing v (toricAlgebra k (chartX B (evOf g)) (chartZ B (evOf g)))) D
            (chartX B (evOf g))
            (algebraMap K[X] E ψ / (evOf g (Multiplicative.ofAdd (mexp (Fin.last n))) : E)) =
          logLambda (chartRing v (toricAlgebra k (chartX B (evOf g)) (chartZ B (evOf g)))) D g) ∧
      logModule (chartRing v (toricAlgebra k (chartX B (evOf g)) (chartZ B (evOf g)))) D'
          (chartX B (evOf g))
          (algebraMap K[X] E ψ / (evOf g (Multiplicative.ofAdd (mexp (Fin.last n))) : E)) =
        Submodule.span (chartRing v (toricAlgebra k (chartX B (evOf g)) (chartZ B (evOf g))))
          {∏ j, (chartX B (evOf g) j) ^ δ j} ∧
      logModule (chartRing v (toricAlgebra k (chartX B (evOf g)) (chartZ B (evOf g))))
          ((∏ j, (chartX B (evOf g) j) ^ δ j)⁻¹ • D') (chartX B (evOf g))
          (algebraMap K[X] E ψ / (evOf g (Multiplicative.ofAdd (mexp (Fin.last n))) : E)) =
        Submodule.span (chartRing v (toricAlgebra k (chartX B (evOf g)) (chartZ B (evOf g))))
          {1} := by
  classical
  -- the degrees `d_j` increase up to the level
  have hmono : ∀ a b : ℕ, a ≤ b → b ≤ n → deg ν Q a ≤ deg ν Q b := by
    intro a b hab hb
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ b _ ih => exact (ih (by omega)).trans (deg_lt_deg_succ hrf hQ (by omega)).le
  have hCL : ∀ a ∈ L, C a ∈ liftsRing L.toSubring.subtype := by
    intro a ha
    rw [← lifts_iff_liftsRing]
    have h := C_mem_lifts L.toSubring.subtype ⟨a, ha⟩
    exact h
  -- link L4: the numerators `D'(ρ_l)` have a degree `< d_{i+1}`
  have hD' : ∀ l, ∃ f : K[X], f.natDegree < deg ν Q (n + 1) ∧
      f ∈ liftsRing L.toSubring.subtype ∧ D' (g l : E) = algebraMap K[X] E f := by
    intro l
    obtain ⟨f₀, hf₀L, hf₀d, hgl⟩ : ∃ f₀ ∈ liftsRing L.toSubring.subtype,
        f₀.natDegree ≤ deg ν Q n ∧ (g l : E) = algebraMap K[X] E f₀ := by
      cases l with
      | inl i => exact ⟨_, hCL _ (huL _), by rw [natDegree_C]; exact Nat.zero_le _, hgu i⟩
      | inr j =>
        refine ⟨Q j, hQL j j.2, ?_, hgQ j⟩
        rw [hQ.natDegree_eq j j.2]
        exact hmono j n (by omega) le_rfl
    obtain ⟨f', hf'L, hf'd, hD'f⟩ := hD'C f₀ hf₀L
    refine ⟨f', ?_, hf'L, by rw [hgl, hD'f]⟩
    have h2 := two_le_idx hrf hQ (j := n) (by omega)
    rw [deg_succ]
    calc f'.natDegree ≤ deg ν Q n + C₀ := by omega
      _ < 2 * deg ν Q n := by omega
      _ ≤ idx ν Q n * deg ν Q n := Nat.mul_le_mul_right _ h2
  obtain ⟨mexp, c, B, hvM, h, hBc, hJ, hprin⟩ := exists_adapted_chart_of_lifts hθ hrf hu hv hQ hgu
    hgQ hψ hψd hψv L hLspan huL hQL hψL D' hD'
  rcases hprin with h0 | ⟨δ, h1, h2⟩
  · -- link L7 (Lemma A11.5): `Λ_{D'} ≠ 0`
    exfalso
    -- `Q 0 = y + a` with `a ∈ L_0`
    have hQ0m := hQ.monic 0 (by omega)
    have hQ0d : (Q 0).natDegree = 1 := by rw [hQ.natDegree_eq 0 (by omega)]; rfl
    have hQ0 := hQ0m.eq_X_add_C hQ0d
    have haL : (Q 0).coeff 0 ∈ L := by
      obtain ⟨y, hy⟩ := (lifts_iff_coeff_lifts _).1 ((lifts_iff_liftsRing _ _).2
        (hQL 0 (by omega))) 0
      rw [← hy]
      exact y.2
    have hnegL : -(Q 0).coeff 0 ∈ L := neg_mem haL
    refine logLambda_ne_bot (chartRing v (toricAlgebra k (chartX B (evOf g)) (chartZ B (evOf g))))
      D' hP (fun i => (g (Sum.inl i) : E)) (algebraMap K[X] E X)
      (algebraMap K[X] E (C (-(Q 0).coeff 0))) g hPX
      (map_C_mem_adjoin hgu L hLspan hnegL) (fun i => ⟨Sum.inl i, rfl⟩)
      ⟨Sum.inr 0, ?_⟩ hD'0 ?_
    · rw [hgQ 0]
      change algebraMap K[X] E (Q 0) = _
      conv_lhs => rw [hQ0]
      rw [map_add, C_neg, map_neg, sub_neg_eq_add]
    · rw [← hJ D']
      exact h0
  · exact ⟨mexp, c, B, δ, hvM, h, hBc, hJ, h1, h2⟩

end Adapted

end T3AdaptedChart

end Singularity
