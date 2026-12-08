/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Chart.EtaleDescent
import Singularity.Monomialization.Chart.OneModel
import Singularity.Monomialization.Chart.RescaledRoot
import Singularity.Monomialization.OneVariable.Progress

/-!
# Hensel up, Hensel down

Lemma 13.3.5 of Volume 10 of the handbook, in the big field `Ω = κ((t^ℝ))`. Let `K` be a function field in `Ω`, `A ⊆ K` a finitely generated `k`-subalgebra with `|A| ≤ 1`, and `θ` the Hensel root over `A` of a monic `G ∈ A[X]` near `θ₀ ∈ A`.

* Part (b): if `deg G = [K(θ) : K]` and `K(θ)` has LM, then `K` has LM.

## Main results

* `coeff_comp_C_mul_X`: the coefficients of `p(aX)` are `a^n p_n`.
* `IsHenselRootNear.exists_isUnitHenselDatumRoot`: the unit Hensel datum `H(X) = G(θ₀ + gX) / g^2` over `A_1 = A[G(θ₀) / g^2]`, with `g = G'(θ₀)`, whose root is `Z = (θ - θ₀) / g`, as after Definition 13.3.1.
* `exists_isAffineModelIn_le`: an affine model of `K` containing `A`.
* `relfinrank_adjoinOne_eq_finrank`: `[K(x) : K]` read over `k` is `[K⟮x⟯ : K]`.
* `hasLM_of_hasLM_adjoinOne`: Lemma 13.3.5(b).

## The proof

The proof is the book's. Part (b) applies LM of `K(θ) = K(Z)` to the affine model `A_0[Z]`, for an affine model `A_0 ⊇ A_1` of `K`, and to `Ψ` together with `H(0)`. In the chart `C'` of `K(Z)` so obtained, `H(0)` is a multiple of the full monomial, and Proposition 13.3.4(b) (`exists_isMonomialChart_descent`) gives a chart of `K` with monomial denominators over `A_0` with the same monomials in `K`. Lemma 13.2.5 (`hasLM_of_oneModel`) concludes.
-/

open Polynomial

universe u

namespace Singularity.Monomialization

open Charts IntermediateField

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- The coefficients of `p(aX)` are `a^n p_n`. -/
theorem coeff_comp_C_mul_X {R : Type*} [CommSemiring R] (p : R[X]) (a : R) (n : ℕ) :
    (p.comp (C a * X)).coeff n = a ^ n * p.coeff n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp, coeff_add, hp, hq, coeff_add, mul_add]
  | monomial m b =>
    rw [monomial_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow, coeff_monomial]
    by_cases h : n = m
    · subst h
      rw [ite_eq_left rfl, ite_eq_left rfl, mul_comm]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h), mul_zero]

/-- The degree `[K(x) : K]`, read in `Ω` over `k`, is the degree `[K⟮x⟯ : K]`. -/
theorem relfinrank_adjoinOne_eq_finrank (K : IntermediateField k (HahnSeries ℝ κ))
    (x : HahnSeries ℝ κ) : K.relfinrank (adjoinOne K x) = Module.finrank K K⟮x⟯ := by
  have h : IntermediateField.extendScalars (le_adjoinOne K x) = IntermediateField.adjoin K {x} :=
    IntermediateField.restrictScalars_injective k <| by
      rw [IntermediateField.extendScalars_restrictScalars, adjoinOne_eq_adjoin_restrictScalars]
  rw [IntermediateField.relfinrank_eq_finrank_of_le (le_adjoinOne K x), h]

variable {K : IntermediateField k (HahnSeries ℝ κ)} {A : Subalgebra k (HahnSeries ℝ κ)}
  {G : (HahnSeries ℝ κ)[X]} {θ₀ θ : HahnSeries ℝ κ}

/-- The unit Hensel datum of a Hensel root, as after Definition 13.3.1 of Volume 10: let `θ` be the Hensel root over `A` of `G` near `θ₀` and `g = G'(θ₀)`. Then `H(X) = G(θ₀ + gX) / g^2` is a unit Hensel datum over `A_1 = A[G(θ₀) / g^2]`, with root `Z = (θ - θ₀) / g`, `deg H = deg G` and `K(Z) = K(θ)`. -/
theorem IsHenselRootNear.exists_isUnitHenselDatumRoot (hA : IsHenselBase K A)
    (hθ : IsHenselRootNear A G θ₀ θ) :
    ∃ (A₁ : Subalgebra k (HahnSeries ℝ κ)) (H : (HahnSeries ℝ κ)[X]) (Z : HahnSeries ℝ κ),
      IsHenselBase K A₁ ∧ A ≤ A₁ ∧ IsUnitHenselDatumRoot A₁ H Z ∧ H.natDegree = G.natDegree ∧
        adjoinOne K Z = adjoinOne K θ := by
  classical
  obtain ⟨hGA, -, hθ₀A, hlt, hGθ, hθθ₀⟩ := hθ
  have hAK : ∀ x ∈ A, x ∈ K := fun x hx => hA.1 hx
  set g := G.derivative.eval θ₀ with hg
  have hg0 : g ≠ 0 := fun h => by
    rw [h, map_zero, zero_pow two_ne_zero] at hlt
    exact not_lt_zero hlt
  have hgpos : 0 < absVal g := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hg0)
  have hG'A : ∀ i, G.derivative.coeff i ∈ A := fun i => by
    rw [coeff_derivative]
    exact mul_mem (hGA _) (add_mem (natCast_mem A i) (one_mem A))
  have hgA : g ∈ A := eval_mem_of_coeff_mem hG'A hθ₀A
  have htA : ∀ i, (taylor θ₀ G).coeff i ∈ A := fun i => by
    rw [taylor_coeff]
    exact eval_mem_of_coeff_mem (coeff_hasseDeriv_mem hGA i) hθ₀A
  set δ := G.eval θ₀ / g ^ 2 with hδ
  have hδ1 : absVal δ < 1 := by
    rw [hδ, map_div₀, map_pow]
    exact (div_lt_one (pow_pos hgpos 2)).2 hlt
  have hδK : δ ∈ K := div_mem (hAK _ (eval_mem_of_coeff_mem hGA hθ₀A)) (pow_mem (hAK _ hgA) 2)
  set A₁ := Algebra.adjoin k (insert δ (A : Set (HahnSeries ℝ κ))) with hA₁
  have hAA₁ : A ≤ A₁ := fun x hx => Algebra.subset_adjoin (Set.mem_insert_of_mem _ hx)
  set H := C (g ^ 2)⁻¹ * (taylor θ₀ G).comp (C g * X) with hH
  have hHc : ∀ n, H.coeff n = (g ^ 2)⁻¹ * (g ^ n * (taylor θ₀ G).coeff n) := fun n => by
    rw [hH, coeff_C_mul, coeff_comp_C_mul_X]
  have hH0 : H.coeff 0 = δ := by
    rw [hHc, pow_zero, one_mul, taylor_coeff_zero, hδ, div_eq_inv_mul]
  have hH1 : H.coeff 1 = 1 := by
    rw [hHc, taylor_coeff_one, ← hg]
    field_simp
  have hHA₁ : ∀ n, H.coeff n ∈ A₁
    | 0 => hH0 ▸ Algebra.subset_adjoin (Set.mem_insert _ _)
    | 1 => hH1 ▸ one_mem A₁
    | n + 2 => by
      have e : (g ^ 2)⁻¹ * (g ^ (n + 2) * (taylor θ₀ G).coeff (n + 2)) =
          g ^ n * (taylor θ₀ G).coeff (n + 2) := by
        field_simp
        ring
      rw [hHc, e]
      exact hAA₁ (mul_mem (pow_mem hgA n) (htA _))
  set Z := (θ - θ₀) / g with hZ
  have hgZ : g * Z = θ - θ₀ := by rw [hZ, mul_div_cancel₀ _ hg0]
  have hZK : Z ∈ adjoinOne K θ :=
    div_mem (sub_mem mem_adjoinOne_self (le_adjoinOne K θ (hAK _ hθ₀A)))
      (le_adjoinOne K θ (hAK _ hgA))
  have hθK : θ ∈ adjoinOne K Z := by
    rw [show θ = g * Z + θ₀ by rw [hgZ, sub_add_cancel]]
    exact add_mem (mul_mem (le_adjoinOne K Z (hAK _ hgA)) mem_adjoinOne_self)
      (le_adjoinOne K Z (hAK _ hθ₀A))
  refine ⟨A₁, H, Z, ⟨Algebra.adjoin_le (Set.insert_subset_iff.2 ⟨hδK, fun x hx => hA.1 hx⟩), ?_,
    fun a ha => absVal_le_one_of_mem_adjoin_insert hA.2.2 hδ1.le ha⟩, hAA₁,
    ⟨⟨hHA₁, ?_, ?_⟩, ?_, ?_⟩, ?_, le_antisymm (adjoinOne_le (le_adjoinOne K θ) hZK)
      (adjoinOne_le (le_adjoinOne K Z) hθK)⟩
  · obtain ⟨t, ht⟩ := hA.2.1
    exact ⟨insert δ t, by rw [Finset.coe_insert, hA₁, ← ht, Algebra.adjoin_insert_adjoin]⟩
  · rw [← coeff_zero_eq_eval_zero, hH0]
    exact hδ1
  · rw [← coeff_zero_eq_eval_zero, coeff_derivative, zero_add, hH1]
    simp
  · rw [hH, eval_mul, eval_C, eval_comp, eval_mul, eval_C, eval_X, taylor_eval, hgZ,
      sub_add_cancel, hGθ, mul_zero]
  · rw [hZ, map_div₀]
    exact (div_lt_one hgpos).2 hθθ₀
  · rw [hH, natDegree_C_mul (inv_ne_zero (pow_ne_zero 2 hg0)), natDegree_comp,
      natDegree_C_mul_X g hg0, mul_one, natDegree_taylor]

/-- Every function field `K` in `Ω` has an affine model containing a given finitely generated `k`-subalgebra `A ⊆ K` with `|A| ≤ 1`: adjoin `A` to any affine model. -/
theorem exists_isAffineModelIn_le (hK : K.FG) (hA : IsHenselBase K A) :
    ∃ A₀ : Subalgebra k (HahnSeries ℝ κ), IsAffineModelIn K A₀ ∧ A ≤ A₀ := by
  obtain ⟨B, hB⟩ := exists_isAffineModelIn hK
  refine ⟨B ⊔ A, ⟨hB.1.sup hA.2.1, fun x hx => (sup_le (fun y hy => hB.2.1 hy) hA.1 hx :),
    fun f hf => ?_, fun a ha => ?_⟩, le_sup_right⟩
  · obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hB.2.2.1 f hf
    exact ⟨a, (le_sup_left : B ≤ B ⊔ A) ha, b, (le_sup_left : B ≤ B ⊔ A) hb, hb0, rfl⟩
  · rw [Algebra.sup_def] at ha
    exact absVal_le_one_of_mem_adjoin (fun x hx => hx.elim (hB.2.2.2 x) (hA.2.2 x)) ha

/-- **Lemma 13.3.5(b)** of Volume 10, Hensel down: let `K` be finitely generated over `k`, `A ⊆ K` a finitely generated `k`-subalgebra with `|A| ≤ 1`, and `θ` the Hensel root over `A` of a monic `G ∈ A[X]` near `θ₀ ∈ A`, with `deg G = [K(θ) : K]`. If `K(θ)` has LM, then `K` has LM. -/
theorem hasLM_of_hasLM_adjoinOne (hK : K.FG) (hA : IsHenselBase K A)
    (hθ : IsHenselRootNear A G θ₀ θ) (hdeg : G.natDegree = Module.finrank K K⟮θ⟯)
    (hLM : HasLM (adjoinOne K θ)) : HasLM K := by
  classical
  obtain ⟨A₁, H, Z, hA₁, -, hH, hHdeg, hKZ⟩ := hθ.exists_isUnitHenselDatumRoot hA
  have hdeg' : H.natDegree = K.relfinrank (adjoinOne K Z) := by
    rw [hHdeg, hdeg, hKZ, relfinrank_adjoinOne_eq_finrank]
  rw [← hKZ] at hLM
  obtain ⟨A₀, hA₀, hA₁A₀⟩ := exists_isAffineModelIn_le hK hA₁
  have hH0K : H.eval 0 ∈ K := by
    rw [← coeff_zero_eq_eval_zero]
    exact hA₁.1 (hH.1.1 0)
  refine hasLM_of_oneModel hA₀ fun Ψ hΨ => ?_
  set Ψ' := if H.eval 0 = 0 then Ψ else insert (H.eval 0) Ψ with hΨ'
  have hΨΨ' : Ψ ⊆ Ψ' := by
    rw [hΨ']
    split_ifs
    exacts [subset_rfl, Finset.subset_insert _ _]
  have hΨ'K : ∀ ψ ∈ Ψ', ψ ∈ adjoinOne K Z ∧ ψ ≠ 0 := by
    intro ψ hψ
    rw [hΨ'] at hψ
    split_ifs at hψ with h0
    · exact ⟨le_adjoinOne K Z (hΨ ψ hψ).1, (hΨ ψ hψ).2⟩
    · rcases Finset.mem_insert.1 hψ with rfl | hψ
      exacts [⟨le_adjoinOne K Z hH0K, h0⟩, ⟨le_adjoinOne K Z (hΨ ψ hψ).1, (hΨ ψ hψ).2⟩]
  obtain ⟨C', hC', hD', hΨC'⟩ := hLM _ (isAffineModelIn_adjoin_insert hA₀ hH.2.2.le) Ψ' hΨ'K
  have hH0 : H.eval 0 / ∏ j, C'.z j ∈ C'.ring := by
    by_cases h0 : H.eval 0 = 0
    · rw [h0, zero_div]
      exact zero_mem _
    · refine (hΨC' _ ?_).2.2 hH.1.2.1
      rw [hΨ', ite_eq_right h0]
      exact Finset.mem_insert_self _ _
  obtain ⟨C, hC, hD, -, hCC'⟩ := exists_isMonomialChart_descent hA₀.1 hA₀.2.1 hA₀.2.2.2
    (hH.mono hA₁A₀) hdeg' hC' hD' hH0
  exact ⟨C, hC, hD, fun ψ hψ => ((hCC' ψ (hΨ ψ hψ).1).1).2 (hΨC' ψ (hΨΨ' hψ)).1⟩

end Singularity.Monomialization
