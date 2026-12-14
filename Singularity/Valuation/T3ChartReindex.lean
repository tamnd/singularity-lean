/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3ToricChartData
import Singularity.Valuation.T3LogDerivationModule

/-!
# The toric chart with the parameters indexed by `Fin m`

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box D12 of the plan for (UP_m) when the value group is not finitely generated. It closes gap G3 of the design note D12-assembly-plan.md. The toric chart of Proposition 7.5.27 of Volume 9 (`T3ToricChartData.exists_isToricChartData`, and the adapted chart of box D7) indexes the parameters `x_j` by `Fin r` with `r` the rank of the image of the weight. Theorem 6.7.4 (box D8) and the property HR take parameters indexed by `Fin m`. Proposition 7.5.27 gives `r = m`, so a reindexing is enough. This file proves that the data of the chart and the module `J_R(D)` do not change under a reindexing of the parameters.

## Main results

* `toricAlgebra_comp_equiv`: the algebra `A' = k[x, z, z⁻¹]` does not change.
* `isToricChartData_comp_equiv`: the facts of Proposition 7.5.27 hold for the reindexed parameters.
* `chartRing_comp_equiv`: the chart ring `R` does not change.
* `logModule_comp_equiv`: the module `J_R(D)` of Definition 6.7.2 does not change.
* `chartX_reindex`, `chartZ_reindex`: the parameters of the reindexed cone basis.
* `finCongrCard`: the bijection `Fin r ≃ Fin m` for `r = m`, the rank of the chart of `exists_isToricChartData` for `ι = Fin m`.
* `exists_isToricChartData_fin`: Proposition 7.5.27 with `ι = Fin m` and the parameters `x_j` indexed by `Fin m`.

## The proof

A reindexing by a bijection `e` does not change the range of `x`, and the algebra `A'`, the chart ring and the module `J_R(D)` depend only on this range and on `z` and `t`. The cone basis is reindexed by `e ⊕ id` (`Module.Basis.reindex`).

## The scope

* The results use no quoted literature and no named hypothesis. `#print axioms` of the main results shows only `propext`, `Classical.choice` and `Quot.sound`.

## References

* The handbook, Volume 9, Section 7.5: Proposition 7.5.27 (Proposition 3.47.5 of Chapter 3), and Section 6.7: Definition 6.7.2. Chapter 7 has no restatement of Section 6.7.
* The research notes on Target T3: A11 (links L4 and L5) and D12-assembly-plan.md (gap G3).
-/

open Polynomial Module Function

namespace Singularity

namespace T3ChartReindex

open T3ToricChart T3ToricChartData

section Algebra

variable {k E Γ₀ : Type*} [Field k] [Field E] [Algebra k E] [LinearOrderedCommGroupWithZero Γ₀]
  {ι ι' κ : Type*}

/-- The algebra `A'` does not change under a reindexing of `x`. -/
theorem toricAlgebra_comp_equiv (x : ι → E) (z : κ → E) (e : ι' ≃ ι) :
    toricAlgebra k (x ∘ e) z = toricAlgebra k x z := by
  rw [toricAlgebra, toricAlgebra, Set.range_comp, e.range_eq_univ, Set.image_univ]

/-- **The data of the chart under a reindexing.** -/
theorem isToricChartData_comp_equiv {v : Valuation E Γ₀} {x : ι → E} {z : κ → E} {c : κ → k}
    {t : E} (h : IsToricChartData v x z c t) (e : ι' ≃ ι) :
    IsToricChartData v (x ∘ e) z c t where
  le_one_const := h.le_one_const
  lt_one_x j := h.lt_one_x (e j)
  eq_one_z := h.eq_one_z
  ne_zero_c := h.ne_zero_c
  mem_t := by
    rw [toricAlgebra_comp_equiv]
    exact h.mem_t
  lt_one_t := h.lt_one_t
  rel l := by
    rw [toricAlgebra_comp_equiv, Set.range_comp, e.range_eq_univ, Set.image_univ]
    exact h.rel l

/-- The chart ring does not change under a reindexing of `x`. -/
theorem chartRing_comp_equiv (v : Valuation E Γ₀) (x : ι → E) (z : κ → E) (e : ι' ≃ ι) :
    chartRing v (toricAlgebra k (x ∘ e) z) = chartRing v (toricAlgebra k x z) := by
  rw [toricAlgebra_comp_equiv]

end Algebra

section Log

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {ι ι' : Type*}

open T3LogDerivationModule in
/-- **The module `J_R(D)` under a reindexing.** Definition 6.7.2 of Volume 9 depends only on the set of parameters. -/
theorem logModule_comp_equiv (R : Subalgebra k K) (D : Derivation k K K) (x : ι → K) (t : K)
    (e : ι' ≃ ι) : logModule R D (x ∘ e) t = logModule R D x t := by
  rw [logModule, logModule]
  congr 1
  have h : logGen D (x ∘ e) t = logGen D x t ∘ Option.map e := by
    funext o
    cases o <;> rfl
  have hs : Set.range (Option.map e) = Set.univ := (Equiv.optionCongr e).range_eq_univ
  rw [h, Set.range_comp, hs, Set.image_univ]

end Log

section Basis

variable {E M : Type*} [Field E] [AddCommGroup M] {ι ι' κ : Type*}

/-- The parameters `x_j` of the cone basis reindexed by `e ⊕ id`. -/
theorem chartX_reindex (B : Basis (ι ⊕ κ) ℤ M) (ev : Multiplicative M →* Eˣ) (e : ι ≃ ι') :
    chartX (B.reindex (Equiv.sumCongr e (Equiv.refl κ))) ev = chartX B ev ∘ e.symm := by
  funext j
  simp [chartX, Basis.reindex_apply]

/-- The units `z_l` of the cone basis reindexed by `e ⊕ id`. -/
theorem chartZ_reindex (B : Basis (ι ⊕ κ) ℤ M) (ev : Multiplicative M →* Eˣ) (e : ι ≃ ι') :
    chartZ (B.reindex (Equiv.sumCongr e (Equiv.refl κ))) ev = chartZ B ev := by
  funext l
  simp [chartZ, Basis.reindex_apply]

end Basis

section Chart

variable {K : Type*} [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
  {k : Type*} [Field k] [Algebra k K] {m : ℕ} {ν : Valuation K[X] Γ₀}
  {u : Multiplicative (Fin m → ℤ) →* Kˣ}
  {E : Type*} [Field E] [Algebra K[X] E] [Algebra k E] [IsScalarTower k K[X] E]
  {v : Valuation E Γ₀}

/-- The reindexing `Fin r ≃ Fin m` of the parameters, for `r = m`. -/
def finCongrCard {r : ℕ} (h : r = Fintype.card (Fin m)) : Fin r ≃ Fin m :=
  finCongr (h.trans (Fintype.card_fin m))

/-- **Proposition 7.5.27 with the parameters indexed by `Fin m`.** The chart of `T3ToricChartData.exists_isToricChartData` for `ι = Fin m`, with the cone basis reindexed so that the parameters `x_j` are indexed by `Fin m`. -/
theorem exists_isToricChartData_fin {θ : Γ₀ →*₀ NNReal} (hθ : StrictMono θ)
    (hrf : T3AdmissibleSequence.IsRF ν k) (hu : T3AdmissibleSequence.IsMonomialBasis ν u)
    (hv : ∀ f, v (algebraMap K[X] E f) = ν f) {n : ℕ} {Q : ℕ → K[X]}
    (hQ : T3AdmissibleSequence.IsAdmissible ν Q (n + 1)) {g : Fin m ⊕ Fin (n + 1) → Eˣ}
    (hgu : ∀ i, (g (Sum.inl i) : E) =
      algebraMap K[X] E (C (u (Multiplicative.ofAdd (Pi.single i 1)) : K)))
    (hgQ : ∀ j : Fin (n + 1), (g (Sum.inr j) : E) = algebraMap K[X] E (Q j))
    {ψ : K[X]} (hψ : ψ.Monic) (hψd : ψ.natDegree = T3AdmissibleSequence.deg ν Q (n + 1))
    (hψv : ν ψ < ν (Q n ^ T3AdmissibleSequence.idx ν Q n)) (L : Subalgebra k K)
    (hLspan : ∀ x ∈ L, x ∈ Submodule.span k (Set.range fun b => (u b : K)))
    (huL : ∀ b, (u b : K) ∈ L)
    (hQL : ∀ j < n + 1, Q j ∈ liftsRing L.toSubring.subtype)
    (hψL : ψ ∈ liftsRing L.toSubring.subtype)
    (W₀ : Finset (Fin m ⊕ Fin (n + 1) → ℤ)) (hW₀ : ∀ a ∈ W₀, 0 ≤ dataWeight θ v g a) :
    ∃ (mexp : Fin (n + 1) → Fin m ⊕ Fin (n + 1) → ℤ) (c : Fin (n + 1) → k)
      (B : Basis (Fin m ⊕ Fin (n + 1)) ℤ (Fin m ⊕ Fin (n + 1) → ℤ)),
      (∀ l, v (evOf g (Multiplicative.ofAdd (mexp l)) : E) =
        ν (Q l ^ T3AdmissibleSequence.idx ν Q l)) ∧
      IsToricChartData v (chartX B (evOf g)) (chartZ B (evOf g)) c
        (algebraMap K[X] E ψ / (evOf g (Multiplicative.ofAdd (mexp (Fin.last n))) : E)) := by
  obtain ⟨mexp, c, -, B, -, hval, -, hdata, -, hr⟩ := exists_isToricChartData hθ hrf hu hv hQ
    hgu hgQ hψ hψd hψv L hLspan huL hQL hψL W₀ hW₀
  let e := finCongrCard hr
  refine ⟨mexp, c, B.reindex (Equiv.sumCongr e (Equiv.refl _)), hval, ?_⟩
  rw [chartX_reindex, chartZ_reindex]
  exact isToricChartData_comp_equiv hdata e.symm

end Chart

end T3ChartReindex

end Singularity
