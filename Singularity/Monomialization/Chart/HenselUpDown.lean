/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Chart.EtaleAscent
import Singularity.Monomialization.Chart.EtaleDescent
import Singularity.Monomialization.Chart.OneModel
import Singularity.Monomialization.Chart.RescaledRoot
import Singularity.Monomialization.OneVariable.Progress

/-!
# Hensel up, Hensel down

Lemma 13.3.5 of Volume 10 of the handbook, in the big field `Ω = κ((t^ℝ))`. Let `K` be a function field in `Ω`, `A ⊆ K` a finitely generated `k`-subalgebra with `|A| ≤ 1`, and `θ` the Hensel root over `A` of a monic `G ∈ A[X]` near `θ₀ ∈ A`.

* Part (a): if `K` has LM, then `K(θ)` has LM.
* Part (b): if `deg G = [K(θ) : K]` and `K(θ)` has LM, then `K` has LM.

## Main results

* `coeff_comp_C_mul_X`: the coefficients of `p(aX)` are `a^n p_n`.
* `IsHenselRootNear.exists_isUnitHenselDatumRoot`: the unit Hensel datum `H(X) = G(θ₀ + gX) / g^2` over `A_1 = A[G(θ₀) / g^2]`, with `g = G'(θ₀)`, whose root is `Z = (θ - θ₀) / g`, as after Definition 13.3.1.
* `exists_isAffineModelIn_le`: an affine model of `K` containing `A`.
* `relfinrank_adjoinOne_eq_finrank`: `[K(x) : K]` read over `k` is `[K⟮x⟯ : K]`.
* `hasLM_adjoinOne_of_isUnitHenselDatumRoot`: Lemma 13.3.5(a) for the root `Z` of a unit Hensel datum over an affine model.
* `hasLM_adjoinOne_of_hasLM`: Lemma 13.3.5(a).
* `hasLM_of_hasLM_adjoinOne`: Lemma 13.3.5(b).

## The proof

The proof is the book's. Part (a) writes each `ψ` of a finite set `Ψ' ⊆ K(Z)^×` as a quotient of two elements `P(Z)` of the affine model `A_0[Z]`, with `P` over `A_0`. A Newton iterate `Z_n` (`exists_newton_iterate`) with `|H(Z_n)| < |P(Z)|` for all these `P` gives `|P(Z_n)| = |P(Z)|`, by the identity `(*)` of Proposition 13.3.4. LM of `K` gives a chart `C` of `K` with monomial denominators over `A_0` in which the `P(Z_n)` and the quotients `H(Z_n) / P(Z_n)` are adapted monomials. Proposition 13.3.4(a) (`isMonomialChart_rootChart`) lifts `C` to a chart `C'` of `K(Z)` with monomial denominators over `A_0[Z]` and the same monomials in `K`, and `(*)` in `R_{C'}` gives `P(Z) = P(Z_n) (1 + (H(Z_n) / P(Z_n)) t)` with `t ∈ R_{C'}`, a monomial times a unit. So each `ψ` is a monomial of `C'`, and Lemma 13.2.5 (`hasLM_of_oneModel`) concludes. The book writes `ψ = P(Z) / b` with `b ∈ A_0`; a quotient of two elements of `A_0[Z]` serves as well, since quotients of monomials are monomials.

Part (b) applies LM of `K(θ) = K(Z)` to the affine model `A_0[Z]`, for an affine model `A_0 ⊇ A_1` of `K`, and to `Ψ` together with `H(0)`. In the chart `C'` of `K(Z)` so obtained, `H(0)` is a multiple of the full monomial, and Proposition 13.3.4(b) (`exists_isMonomialChart_descent`) gives a chart of `K` with monomial denominators over `A_0` with the same monomials in `K`. Lemma 13.2.5 (`hasLM_of_oneModel`) concludes.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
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
  obtain ⟨C, hC, hD, -, -, -, hCC'⟩ := exists_isMonomialChart_descent hA₀.1 hA₀.2.1 hA₀.2.2.2
    (hH.mono hA₁A₀) hdeg' hC' hD' hH0
  exact ⟨C, hC, hD, fun ψ hψ => ((hCC' ψ (hΨ ψ hψ).1).1).2 (hΨC' ψ (hΨΨ' hψ)).1⟩

/-- **Lemma 13.3.5(a)** of Volume 10, Hensel up, for the root of a unit Hensel datum: let `A_0` be an affine model of `K` and `Z` the root of a unit Hensel datum `H` over `A_0`. If `K` has LM, then `K(Z)` has LM. -/
theorem hasLM_adjoinOne_of_isUnitHenselDatumRoot {A₀ : Subalgebra k (HahnSeries ℝ κ)}
    {H : (HahnSeries ℝ κ)[X]} {Z : HahnSeries ℝ κ} (hA₀ : IsAffineModelIn K A₀)
    (hH : IsUnitHenselDatumRoot A₀ H Z) (hLM : HasLM K) : HasLM (adjoinOne K Z) := by
  classical
  obtain ⟨⟨hHc, hH0, hH1⟩, hHZ, hZ1⟩ := hH
  set B₀ := Algebra.adjoin k (insert Z (A₀ : Set (HahnSeries ℝ κ))) with hB₀def
  have hB₀ : IsAffineModelIn (adjoinOne K Z) B₀ := isAffineModelIn_adjoin_insert hA₀ hZ1.le
  have hA₀1 : ∀ a ∈ A₀, absVal a ≤ 1 := hA₀.2.2.2
  have hA₀K : ∀ a ∈ A₀, a ∈ K := fun a ha => hA₀.2.1 ha
  have hA₀B₀ : A₀ ≤ B₀ := fun x hx => Algebra.subset_adjoin (Set.mem_insert_of_mem _ hx)
  have hint : ∀ i, H.coeff i ∈ (absVal (κ := κ)).integer := fun i => hA₀1 _ (hHc i)
  -- the key step: finitely many nonzero elements of `A_0[Z]` are monomials of one chart
  have key : ∀ S : Finset (HahnSeries ℝ κ), (∀ s ∈ S, s ∈ B₀ ∧ s ≠ 0) →
      ∃ C' : Chart k κ, IsMonomialChart (adjoinOne K Z) C' ∧ HasMonomialDenominators C' B₀ ∧
        ∀ s ∈ S, IsMonomial C' s := by
    intro S hS
    have hpoly : ∀ s ∈ S, ∃ Q : (HahnSeries ℝ κ)[X], (∀ i, Q.coeff i ∈ A₀) ∧ Q.eval Z = s := by
      intro s hs
      obtain ⟨p, hp⟩ := mem_adjoin_insert_iff.1 (hS s hs).1
      exact ⟨p.map (algebraMap A₀ (HahnSeries ℝ κ)), fun i => by
        rw [coeff_map]
        exact (p.coeff i).2, by rw [← hp, aeval_eq_eval_map]⟩
    choose! Q hQA hQZ using hpoly
    have hpos : ∀ s ∈ S, 0 < absVal s := fun s hs =>
      pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 (hS s hs).2)
    -- the Newton iterate `w = Z_N` with `|H(w)| < |s|` for `s ∈ S`
    obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ s ∈ S, absVal (H.eval 0) ^ N < absVal s := by
      choose! n hn using fun s (hs : s ∈ S) => exists_pow_lt_of_lt_one (hpos s hs) hH0
      exact ⟨S.sup n, fun s hs =>
        (pow_le_pow_of_le_one zero_le hH0.le (Finset.le_sup hs)).trans_lt (hn s hs)⟩
    obtain ⟨a, ha, e, he, he1, ⟨s₁, hs₁, hw⟩, ⟨s₂, hs₂, hHw⟩⟩ :=
      exists_newton_iterate hA₀1 ⟨hHc, hH0, hH1⟩ N
    set w := a / e with hwdef
    have hw1 : absVal w < 1 := by
      rw [hw, map_mul]
      exact (mul_le_of_le_one_right zero_le
        (absVal_le_one_of_mem_awayIn hA₀1 he he1 hs₁)).trans_lt hH0
    have hHwS : ∀ s ∈ S, absVal (H.eval w) < absVal s := fun s hs => by
      rw [hHw, map_mul, map_pow]
      refine (mul_le_of_le_one_right zero_le
        (absVal_le_one_of_mem_awayIn hA₀1 he he1 hs₂)).trans_lt ?_
      exact (pow_le_pow_of_le_one zero_le hH0.le (Nat.lt_two_pow_self (n := N)).le).trans_lt
        (hN s hs)
    have hH'w : absVal (H.derivative.eval w) = 1 := by
      have h := absVal_eval_sub_eval_le H.derivative (coeff_derivative_mem_integer hint) (y := 0)
        hw1.le (by simp)
      rw [sub_zero] at h
      rw [← hH1]
      exact Valuation.map_eq_of_sub_lt _ (h.trans_lt (hw1.trans_eq hH1.symm))
    have hZw : absVal (Z - w) < 1 := (Valuation.map_sub _ _ _).trans_lt (max_lt hZ1 hw1)
    have hwK : w ∈ K := div_mem (hA₀K _ ha) (hA₀K _ he)
    have hQwK : ∀ s ∈ S, (Q s).eval w ∈ K := fun s hs =>
      eval_mem_of_coeff_mem (S := K.toSubalgebra) (fun i => hA₀K _ (hQA s hs i)) hwK
    have hHwK : H.eval w ∈ K :=
      eval_mem_of_coeff_mem (S := K.toSubalgebra) (fun i => hA₀K _ (hHc i)) hwK
    -- `|P(w)| = |P(Z)|`, by `(*)` in `R_{A_0[Z]}`
    have hB₀1 : ∀ x ∈ localRing B₀, absVal x ≤ 1 := fun x hx =>
      absVal_le_one_of_mem_localRing hB₀.2.2.2 hx
    have hwA₀ : w ∈ localRing A₀ := ⟨a, ha, e, he, he1, rfl⟩
    have hQw : ∀ s ∈ S, absVal ((Q s).eval w) = absVal s := fun s hs => by
      obtain ⟨t, ht, hdiff⟩ := exists_eval_sub_eval_eq_mul (R := localRing B₀) hB₀1
        (fun x hx h1 => inv_mem_localRing hx h1) (fun i => mem_localRing_of_mem (hA₀B₀ (hHc i)))
        (fun i => mem_localRing_of_mem (hA₀B₀ (hQA s hs i)))
        (mem_localRing_of_mem (Algebra.subset_adjoin (Set.mem_insert _ _)))
        (localRing_mono hA₀B₀ hwA₀) hHZ hH'w hZw
      rw [hQZ s hs] at hdiff
      refine Valuation.map_eq_of_sub_lt _ ?_
      rw [show (Q s).eval w - s = -(H.eval w * t) by rw [← hdiff]; ring, Valuation.map_neg,
        map_mul]
      exact (mul_le_of_le_one_right zero_le (hB₀1 t ht)).trans_lt (hHwS s hs)
    have hQw0 : ∀ s ∈ S, (Q s).eval w ≠ 0 := fun s hs h => by
      have h' := hQw s hs
      rw [h, map_zero] at h'
      exact (hS s hs).2 ((Valuation.zero_iff _).1 h'.symm)
    -- LM of `K` for the values `P(w)` and the quotients `H(w) / P(w)`
    set Ψ : Finset (HahnSeries ℝ κ) := (S.image (fun s => (Q s).eval w) ∪
      S.image (fun s => H.eval w / (Q s).eval w)).filter (· ≠ 0) with hΨdef
    have hΨ : ∀ ψ ∈ Ψ, ψ ∈ K ∧ ψ ≠ 0 := by
      intro ψ hψ
      rw [hΨdef, Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hψ
      obtain ⟨⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩, h0⟩ := hψ
      · exact ⟨hQwK s hs, h0⟩
      · exact ⟨div_mem hHwK (hQwK s hs), h0⟩
    obtain ⟨C, hC, hD, hΨC⟩ := hLM A₀ hA₀ Ψ hΨ
    have hmem₁ : ∀ s ∈ S, (Q s).eval w ∈ Ψ := fun s hs =>
      Finset.mem_filter.2 ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hs), hQw0 s hs⟩
    have hmem₂ : ∀ s ∈ S, H.eval w ≠ 0 → H.eval w / (Q s).eval w ∈ Ψ := fun s hs h0 =>
      Finset.mem_filter.2 ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ hs),
        div_ne_zero h0 (hQw0 s hs)⟩
    -- the ascent, Proposition 13.3.4(a)
    have hA₀C : A₀ ≤ C.ring := fun x hx => hD.1 hx
    obtain ⟨hC', hR', -, -, -, -, hmono, hden⟩ :=
      isMonomialChart_rootChart hC (H := H) ⟨⟨fun i => hA₀C (hHc i), hH0, hH1⟩, hHZ, hZ1⟩
    refine ⟨rootChart C Z, hC', hden A₀ hD, fun s hs => ?_⟩
    have hC1 : ∀ x ∈ C.ring, absVal x ≤ 1 := fun x hx =>
      absVal_le_one_of_mem_localRing hC.model.2.2.2 hx
    have hT1 : ∀ x ∈ Algebra.adjoin k (insert Z (C.ring : Set (HahnSeries ℝ κ))), absVal x ≤ 1 :=
      fun x hx => absVal_le_one_of_mem_adjoin_insert hC1 hZ1.le hx
    have hCR : C.ring ≤ (rootChart C Z).ring := by
      rw [hR']
      exact le_localRing_adjoin_insert
    have hR'1 : ∀ x ∈ (rootChart C Z).ring, absVal x ≤ 1 := fun x hx => by
      rw [hR'] at hx
      exact absVal_le_one_of_mem_localRing hT1 hx
    have hR'u : ∀ x ∈ (rootChart C Z).ring, absVal x = 1 → x⁻¹ ∈ (rootChart C Z).ring :=
      fun x hx h1 => by
        rw [hR'] at hx ⊢
        exact inv_mem_localRing hx h1
    have hZC' : Z ∈ (rootChart C Z).ring := by
      rw [hR']
      exact mem_localRing_of_mem (Algebra.subset_adjoin (Set.mem_insert _ _))
    have hwC : w ∈ C.ring := by
      rw [hwdef, div_eq_mul_inv]
      exact mul_mem (hA₀C ha) (inv_mem_localRing (hA₀C he) he1)
    have hQwM : IsMonomial (rootChart C Z) ((Q s).eval w) :=
      (hmono _ (hQwK s hs)).1.1 (hΨC _ (hmem₁ s hs)).1
    -- `(*)` in `R_{C'}`: `P(Z) = P(w) + H(w) t`
    obtain ⟨t, ht, hdiff⟩ := exists_eval_sub_eval_eq_mul hR'1 hR'u
      (fun i => hCR (hA₀C (hHc i))) (fun i => hCR (hA₀C (hQA s hs i))) hZC' (hCR hwC) hHZ hH'w
      hZw
    rw [hQZ s hs] at hdiff
    by_cases h0 : H.eval w = 0
    · rw [h0, zero_mul, sub_eq_zero] at hdiff
      rw [hdiff]
      exact hQwM
    · set q := H.eval w / (Q s).eval w with hqdef
      have hq := hΨC q (hmem₂ s hs h0)
      have hq1 : absVal q < 1 := by
        rw [hqdef, map_div₀, hQw s hs]
        exact (div_lt_one (hpos s hs)).2 (hHwS s hs)
      have hqt : absVal (q * t) < 1 := by
        rw [map_mul]
        exact (mul_le_of_le_one_right zero_le (hR'1 t ht)).trans_lt hq1
      have hu : 1 + q * t ∈ (rootChart C Z).ring :=
        add_mem (one_mem _) (mul_mem (hCR (hq.2.1 hq1.le)) ht)
      have hu1 : absVal (1 + q * t) = 1 := Valuation.map_one_add_of_lt _ hqt
      have huC' : IsUnitIn (rootChart C Z).ring (1 + q * t) :=
        ⟨hu, fun h => by rw [h, map_zero] at hu1; exact zero_ne_one hu1, hR'u _ hu hu1⟩
      have hmul : (Q s).eval w * q = H.eval w := mul_div_cancel₀ _ (hQw0 s hs)
      have hs_eq : s = (Q s).eval w * (1 + q * t) := by linear_combination hdiff - t * hmul
      rw [hs_eq]
      exact isMonomial_mul hC'.z_ne_zero hQwM (isMonomial_of_isUnitIn huC')
  refine hasLM_of_oneModel hB₀ fun Ψ' hΨ' => ?_
  choose! num hnum den hden hden0 hnd using fun ψ (hψ : ψ ∈ Ψ') => hB₀.2.2.1 ψ (hΨ' ψ hψ).1
  obtain ⟨C', hC', hD', hS⟩ := key (Ψ'.image num ∪ Ψ'.image den) (by
    intro s hs
    rcases Finset.mem_union.1 hs with h | h <;> obtain ⟨ψ, hψ, rfl⟩ := Finset.mem_image.1 h
    · refine ⟨hnum ψ hψ, fun h0 => (hΨ' ψ hψ).2 ?_⟩
      rw [hnd ψ hψ, h0, zero_div]
    · exact ⟨hden ψ hψ, hden0 ψ hψ⟩)
  refine ⟨C', hC', hD', fun ψ hψ => ?_⟩
  rw [hnd ψ hψ, div_eq_mul_inv]
  exact isMonomial_mul hC'.z_ne_zero (hS _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hψ)))
    (isMonomial_inv (hS _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hψ))))

/-- **Lemma 13.3.5(a)** of Volume 10, Hensel up: let `K` be finitely generated over `k`, `A ⊆ K` a finitely generated `k`-subalgebra with `|A| ≤ 1`, and `θ` the Hensel root over `A` of a monic `G ∈ A[X]` near `θ₀ ∈ A`. If `K` has LM, then `K(θ)` has LM. -/
theorem hasLM_adjoinOne_of_hasLM (hK : K.FG) (hA : IsHenselBase K A)
    (hθ : IsHenselRootNear A G θ₀ θ) (hLM : HasLM K) : HasLM (adjoinOne K θ) := by
  obtain ⟨A₁, H, Z, hA₁, -, hH, -, hKZ⟩ := hθ.exists_isUnitHenselDatumRoot hA
  obtain ⟨A₀, hA₀, hA₁A₀⟩ := exists_isAffineModelIn_le hK hA₁
  rw [← hKZ]
  exact hasLM_adjoinOne_of_isUnitHenselDatumRoot hA₀ (hH.mono hA₁A₀) hLM

end Singularity.Monomialization
