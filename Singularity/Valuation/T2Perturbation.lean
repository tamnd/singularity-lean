/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T2Assembly
import Singularity.Valuation.T1PerturbationSeparable

/-!
# Perturbation over the union base for Target T2

This file is a step to Target T2 of the milestone HR2 (issue #580). The file `Singularity/Valuation/T2Assembly.lean` states fourteen named hypotheses of Target T2. This file proves one of them, `Singularity.T2Assembly.Perturbation` (Volume 9, Lemma 5.4.3 of the handbook), from one smaller named hypothesis, `UnionBaseMaximal`.

## The statement

Let `B` be the union base `h(k(x^G))` in `Ω`, let `θ` be a coordinate of `L` over `B`, and let `y₀ ≠ 0` with `v(y₀) ≤ v(θ - b)` for each `b ∈ B`. We use multiplicative notation: a smaller value means that two elements are nearer. Let `θ' ∈ L` with `v(θ' - θ) < v(y₀)`. Then `θ'` is a coordinate of `L` over `B` (Lemma 5.4.3).

## Main results

* `Singularity.T2Perturbation.perturbation_of_unionBaseMaximal`: `UnionBaseMaximal p r` gives `Singularity.T2Assembly.Perturbation p r`.
* `Singularity.T2Perturbation.IsCoordinateOver.of_perturbation`: Lemma 5.4.3 over an algebraically maximal base `B` in `Ω`, when each intermediate field is dense in its henselization.
* `Singularity.T2Perturbation.IsCoordinateOver.exists_le`: a coordinate is farther from each element algebraic over `B` than from some element of `B` (Lemma 4.5.6 in the weak form).
* `Singularity.T2Perturbation.IsCoordinateOver.mem_henselization_of_perturbation`: the coordinate `θ` lies in `B(θ')^h`.
* `Singularity.T2Perturbation.IsCoordinateOver.isSeparable_of_perturbation`: the coordinate `θ` is separable over `B(θ')^h`.

## The hypothesis

* `UnionBaseMaximal`: in the setting of Section 5.4, the union base `B` is algebraically maximal. This is Lemma 5.4.1, part 3, of the handbook (from Theorem 5.2.6 or Theorem 5.11.3), the kernel K1 of the checklist of Target T2.

## The proof

The proof is the proof of the merged Lean form of Lemma 4.5.18 (`Singularity.T1Perturbation.perturbation_holds` and `Singularity.T1PerturbationSeparable.perturbationSeparable_holds`) with the union base `B` in place of the monomial base `k(z)^h`. The density of Lemma 4.5.1 is proved in the setting of Target T2 (`Singularity.T2Assembly.exists_valuation_sub_lt`). The algebraic maximality is the hypothesis `UnionBaseMaximal`.

1. The distance (step (i) of the proof of Lemma 5.4.3). For `b ∈ B`, `v(θ' - θ) < v(y₀) ≤ v(θ - b)`, so `v(θ' - b) = v(θ - b)`.
2. The transcendence (step (ii)). Let `θ'` be algebraic over `B`. The field `B` is algebraically maximal, so some `a ∈ B` has `v(θ - a) ≤ v(θ - θ') < v(y₀)`. This is false.
3. The value and the residue. The field `L` does not change, so these conditions are the conditions for `θ`.
4. The henselization (step (iii)). The element `θ'` is algebraic over `B(θ)`, and transcendental over `B`. By the exchange property, `θ` is algebraic over `D₀ = B(θ')^h`. The distance of `θ` to `B(θ^p)^h` is at least `v(y₀)`, so `θ` is separable over `D₀` (`isSeparable_of_perturbation`). A conjugate `θ* ≠ θ` of `θ` over `D₀` would give a contradiction with the bound for the Taylor coefficients (`Singularity.T1Perturbation.false_of_isConj`). So `θ ∈ D₀`, and `L = B(θ)^h = B(θ')^h`.

## What is not proved

* `UnionBaseMaximal` is not proved here. It is the kernel K1 of Target T2.
* The other thirteen hypotheses of `Singularity.T2Assembly.T2Hypotheses` are not proved here. Target T2 is not proved here.

## References

* The handbook, Volume 9, Section 5.4 (Lemma 5.4.1, part 3, and Lemma 5.4.3) and Section 4.5 (Lemmas 4.5.1, 4.5.2, 4.5.6 and 4.5.18).
-/

open Polynomial IntermediateField

namespace Singularity

namespace T2Perturbation

universe u

open T1Perturbation T1PerturbationSeparable T2Assembly

/-! ### Coordinates over an algebraically maximal base -/

section Coordinate

variable {Ω : Type*} [Field Ω] [IsAlgClosed Ω] {k : Type*} [Field k] [Algebra k Ω]
  {W : ValuationSubring Ω} {B L : IntermediateField k Ω} {θ : Ω}

/-- The base `B` lies in `L = B(θ)^h`. -/
theorem IsCoordinateOver.base_le (h : IsCoordinateOver W B L θ) : B ≤ L := by
  rw [← h.henselization_eq]
  exact le_sup_left.trans (isHenselizationIn_henselization W.valuation _).le

omit [IsAlgClosed Ω] in
/-- A coordinate is not in the base: `θ - a ≠ 0` for `a ∈ B`. -/
theorem IsCoordinateOver.sub_ne_zero_of_mem (h : IsCoordinateOver W B L θ) {a : Ω} (ha : a ∈ B) :
    θ - a ≠ 0 := by
  obtain ⟨y, hy, hdist⟩ := h.distance
  intro h0
  have := hdist a ha
  rw [h0, map_zero, le_zero_iff, Valuation.zero_iff] at this
  exact hy this

/-- **No best approximation** (Volume 9, Lemma 4.5.2 of the handbook, over the base `B`). For each `a ∈ B` there is `a' ∈ B` with `v(θ - a') < v(θ - a)`. -/
theorem IsCoordinateOver.exists_lt (h : IsCoordinateOver W B L θ) {a : Ω} (ha : a ∈ B) :
    ∃ a' ∈ B, W.valuation (θ - a') < W.valuation (θ - a) := by
  obtain ⟨b, hb, hlt⟩ := exists_sub_lt_of_immediate (IsCoordinateOver.base_le h) h.value
    h.residue (L.sub_mem h.mem (IsCoordinateOver.base_le h ha))
    (IsCoordinateOver.sub_ne_zero_of_mem h ha)
  refine ⟨a + b, add_mem ha hb, ?_⟩
  rw [← sub_sub]
  exact hlt

/-- **The roots are far** (Volume 9, Lemma 4.5.6 of the handbook, in the weak form, over the base `B`). Let `B` be algebraically maximal, and let `α` be algebraic over `B`. Then some `a ∈ B` has `v(θ - a) ≤ v(θ - α)`. -/
theorem IsCoordinateOver.exists_le (hB : IsAlgebraicallyMaximalIn B W.valuation)
    (h : IsCoordinateOver W B L θ) {α : Ω} (hα : IsAlgebraic B α) :
    ∃ a ∈ B, W.valuation (θ - a) ≤ W.valuation (θ - α) := by
  obtain ⟨b, hb⟩ := exists_bestApprox_of_isAlgebraicallyMaximalIn W.valuation hB hα
  refine ⟨b, b.2, ?_⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨a', ha', hlt'⟩ := IsCoordinateOver.exists_lt h b.2
  have h1 : W.valuation (α - b) = W.valuation (θ - b) := by
    have e : α - b = (θ - b) - (θ - α) := by ring
    rw [e, Valuation.map_sub_eq_of_lt_left _ hlt]
  have h2 : W.valuation (α - a') < W.valuation (θ - b) := by
    have e : α - a' = (θ - a') - (θ - α) := by ring
    rw [e]
    exact (Valuation.map_sub _ _ _).trans_lt (max_lt hlt' hlt)
  have h3 := hb ⟨a', ha'⟩
  simp only [IntermediateField.algebraMap_apply] at h3
  rw [h1] at h3
  exact absurd (h3.trans_lt h2) (lt_irrefl _)

/-- **The perturbation is transcendental** (Volume 9, Lemma 5.4.3, step (ii) of the proof). Let `B` be algebraically maximal, and let `v(θ' - θ) < v(y₀) ≤ v(θ - b)` for each `b ∈ B`. Then `θ'` is transcendental over `B`. -/
theorem IsCoordinateOver.transcendental_of_perturbation
    (hB : IsAlgebraicallyMaximalIn B W.valuation) (h : IsCoordinateOver W B L θ) {θ' y₀ : Ω}
    (hdist : ∀ b ∈ B, W.valuation y₀ ≤ W.valuation (θ - b))
    (hclose : W.valuation (θ' - θ) < W.valuation y₀) : Transcendental B θ' := by
  intro halg
  obtain ⟨a, ha, hle⟩ := IsCoordinateOver.exists_le hB h halg
  have hc' : W.valuation (θ - θ') < W.valuation y₀ := by
    rw [Valuation.map_sub_swap]
    exact hclose
  exact lt_irrefl _ ((hdist a ha).trans_lt (hle.trans_lt hc'))

/-- **The coordinate lies in `B(θ')^h`** (Volume 9, Lemma 5.4.3, step (iii) of the proof, with Lemma 4.5.18, parts (iv) and (v)). Let `B` be algebraically maximal, let `θ` be a coordinate of `L` over `B`, and let `θ' ∈ L` with `v(θ' - θ) < v(y₀) ≤ v(θ - b)` for each `b ∈ B`. Let `B(θ)` be dense near `θ'`, and let `θ` be separable over `D₀ = B(θ')^h`. Then `θ ∈ D₀`. -/
theorem IsCoordinateOver.mem_henselization_of_perturbation
    (hB : IsAlgebraicallyMaximalIn B W.valuation) (h : IsCoordinateOver W B L θ) {θ' y₀ : Ω}
    (hy₀ : y₀ ≠ 0) (hdist : ∀ b ∈ B, W.valuation y₀ ≤ W.valuation (θ - b))
    (hclose : W.valuation (θ' - θ) < W.valuation y₀)
    (hdense : ∀ y : Ω, y ≠ 0 → ∃ c ∈ B ⊔ k⟮θ⟯, W.valuation (θ' - c) < W.valuation y)
    (hsep : IsSeparable (henselization W.valuation (B ⊔ k⟮θ'⟯)) θ) :
    θ ∈ henselization W.valuation (B ⊔ k⟮θ'⟯) := by
  classical
  set D := henselization W.valuation (B ⊔ k⟮θ'⟯) with hDdef
  have hDh := isHenselizationIn_henselization W.valuation (B ⊔ k⟮θ'⟯)
  have : HenselianLocalRing (W.valuation.valuationSubring.comap (algebraMap D Ω)) :=
    hDh.isHenselianIn
  have hBD : B ≤ D := le_sup_left.trans hDh.le
  have hθ'D : θ' ∈ D :=
    hDh.le ((le_sup_right : k⟮θ'⟯ ≤ B ⊔ k⟮θ'⟯) (mem_adjoin_simple_self k θ'))
  by_contra hθD
  have hbot : θ ∉ (⊥ : Subalgebra D Ω) := fun hmem => by
    obtain ⟨d, hd⟩ := Algebra.mem_bot.1 hmem
    apply hθD
    rw [← hd]
    exact d.2
  obtain ⟨θs, hne, hconj⟩ :=
    (notMem_iff_exists_ne_and_isConjRoot hsep (IsAlgClosed.splits _)).1 hbot
  have hinv : ∀ g : D[X], W.valuation (aeval θs g) = W.valuation (aeval θ g) :=
    valuation_aeval_eq_of_isConjRoot W.valuation hsep (IsAlgClosed.splits _) hconj
  set Λ := W.valuation (θs - θ) with hΛ
  -- `Λ ≤ v(θ - a)` for each `a ∈ B`.
  have hΛa : ∀ a ∈ B, Λ ≤ W.valuation (θ - a) := by
    intro a ha
    have h1 := hinv (X - C ⟨a, hBD ha⟩)
    simp only [map_sub, aeval_X, aeval_C, IntermediateField.algebraMap_apply] at h1
    have e : θs - θ = (θs - a) - (θ - a) := by ring
    rw [hΛ, e]
    exact (Valuation.map_sub _ _ _).trans (max_le h1.le le_rfl)
  -- The weight `ρ = max(Λ, v(y₀))`.
  set ρ := max Λ (W.valuation y₀) with hρ
  have hρα : ∀ α : Ω, IsAlgebraic B α → ρ ≤ W.valuation (θ - α) := by
    intro α hα
    obtain ⟨a, ha, hle⟩ := IsCoordinateOver.exists_le hB h hα
    exact (max_le (hΛa a ha) (hdist a ha)).trans hle
  -- The element `c ∈ B(θ)` near `θ'`.
  have hy : ∃ y : Ω, y ≠ 0 ∧ W.valuation y ≤ Λ ∧ W.valuation y ≤ W.valuation y₀ := by
    rcases le_total Λ (W.valuation y₀) with hle | hle
    · exact ⟨θs - θ, sub_ne_zero.2 hne.symm, le_rfl, hle⟩
    · exact ⟨y₀, hy₀, hle, le_rfl⟩
  obtain ⟨y, hy0, hyΛ, hyy₀⟩ := hy
  obtain ⟨c, hc, hθ'c⟩ := hdense y hy0
  -- The element `c` is `P(θ) / R(θ)` with `P, R ∈ B[X]`.
  rw [← restrictScalars_adjoin_eq_sup, mem_restrictScalars] at hc
  obtain ⟨P₀, R₀, hPR₀⟩ := (mem_adjoin_simple_iff B c).1 hc
  obtain ⟨P, R, hPR, hR0⟩ : ∃ P R : B[X], c = aeval θ P / aeval θ R ∧ aeval θ R ≠ 0 := by
    by_cases h0 : aeval θ R₀ = 0
    · refine ⟨0, 1, ?_, by rw [map_one]; exact one_ne_zero⟩
      rw [hPR₀, h0, div_zero, map_zero, zero_div]
    · exact ⟨P₀, R₀, hPR₀, h0⟩
  -- The polynomials over `D`.
  set ι : B →+* D := (inclusion hBD).toRingHom with hι
  have hmapD : ∀ (Q : B[X]) (x : Ω), aeval x (Q.map ι) = aeval x Q :=
    fun Q x => aeval_map_inclusion hBD Q x
  set θ'D : D := ⟨θ', hθ'D⟩
  have hg := hinv (P.map ι - C θ'D * R.map ι)
  have hRs := hinv (R.map ι)
  simp only [map_sub, map_mul, aeval_C, hmapD, IntermediateField.algebraMap_apply] at hg hRs
  refine false_of_isConj (W := W) (P.map (algebraMap B Ω)) (R.map (algebraMap B Ω))
    (θs := θs) (θ' := θ') (ρ := ρ) (le_max_left _ _) hne.symm ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rwa [eval_map_algebraMap]
  · rw [eval_map_algebraMap, eval_map_algebraMap, eval_map_algebraMap, eval_map_algebraMap]
    exact hg
  · rw [eval_map_algebraMap, eval_map_algebraMap]
    exact hRs
  · intro i
    have e : P.map (algebraMap B Ω) - X * R.map (algebraMap B Ω) =
        (P - X * R).map (algebraMap B Ω) := by
      rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_X]
    rw [e]
    exact valuation_hasseDeriv_mul_pow_le_of_isAlgebraic θ hρα _ i
  · exact valuation_hasseDeriv_mul_pow_le_of_isAlgebraic θ hρα R
  · rw [Valuation.map_sub_swap]
    exact hclose.trans_le (le_max_right _ _)
  · rw [eval_map_algebraMap, eval_map_algebraMap, ← hPR, Valuation.map_sub_swap]
    exact hθ'c.trans_le hyΛ

/-- **Separability in the perturbation lemma** (Volume 9, Lemma 5.4.3, step (iii) of the proof, with Lemma 4.5.18, parts (ii) and (iii)). Let `k` have the characteristic `p`, let `B` be algebraically maximal, let `θ` be a coordinate of `L` over `B`, and let `θ' ∈ L` with `v(θ' - θ) < v(y₀) ≤ v(θ - b)` for each `b ∈ B`. Let `B(θ^p)` be dense in its henselization. Then `θ` is separable over `D₀ = B(θ')^h`. The proof is the proof of `Singularity.T1PerturbationSeparable.perturbationSeparable_holds` over the base `B`. -/
theorem IsCoordinateOver.isSeparable_of_perturbation (p : ℕ) [CharP k p]
    (hB : IsAlgebraicallyMaximalIn B W.valuation) (h : IsCoordinateOver W B L θ) {θ' y₀ : Ω}
    (hθ'L : θ' ∈ L) (hdist : ∀ b ∈ B, W.valuation y₀ ≤ W.valuation (θ - b))
    (hclose : W.valuation (θ' - θ) < W.valuation y₀)
    (hdense : ∀ u ∈ henselization W.valuation (B ⊔ k⟮θ ^ p⟯),
      ∃ c ∈ B ⊔ k⟮θ ^ p⟯, W.valuation (u - c) < W.valuation y₀) :
    IsSeparable (henselization W.valuation (B ⊔ k⟮θ'⟯)) θ := by
  classical
  set D := henselization W.valuation (B ⊔ k⟮θ'⟯) with hDdef
  have hDh := isHenselizationIn_henselization W.valuation (B ⊔ k⟮θ'⟯)
  have hBD : B ≤ D := le_sup_left.trans hDh.le
  have hθ'D : θ' ∈ D :=
    hDh.le ((le_sup_right : k⟮θ'⟯ ≤ B ⊔ k⟮θ'⟯) (mem_adjoin_simple_self k θ'))
  -- The transcendence of `θ'` over `B`.
  have htr := IsCoordinateOver.transcendental_of_perturbation hB h hdist hclose
  -- `θ'` is algebraic over `B(θ)`, so `θ` is algebraic over `D₀`.
  set F₁ : IntermediateField k Ω := B ⊔ k⟮θ⟯ with hF₁
  have hθ'alg : IsAlgebraic F₁ θ' := by
    have hmem : θ' ∈ henselizationOver (F := F₁) W.valuation.valuationSubring := by
      have := h.henselization_eq ▸ hθ'L
      exact this
    exact (mem_separableClosure_iff.1
      (henselizationOver_le_separableClosure _ hmem)).isIntegral.isAlgebraic
  have hBadj : adjoin k (B : Set Ω) ≤ B := adjoin_le_iff.2 le_rfl
  have hle₁ : F₁ ≤ adjoin k (insert θ (B : Set Ω)) :=
    sup_le (fun b hb => subset_adjoin k _ (Set.mem_insert_of_mem _ hb))
      (adjoin_simple_le_iff.2 (subset_adjoin k _ (Set.mem_insert _ _)))
  have hle₂ : adjoin k (insert θ' (B : Set Ω)) ≤ D := by
    rw [adjoin_le_iff]
    rintro b (rfl | hb)
    · exact hθ'D
    · exact hBD hb
  have hθalg : IsAlgebraic D θ :=
    isAlgebraic_of_le hle₂ (isAlgebraic_adjoin_insert_of_transcendental
      (fun halg => htr (isAlgebraic_of_le hBadj halg)) (isAlgebraic_of_le hle₁ hθ'alg))
  have hint : IsIntegral D θ := hθalg.isIntegral
  rcases CharP.char_is_prime_or_zero k p with hp | rfl
  swap
  · -- Characteristic `0`.
    have : CharZero k := CharP.charP_to_charZero k
    have : CharZero D := charZero_of_injective_algebraMap (algebraMap k D).injective
    exact (minpoly.irreducible hint).separable
  -- Characteristic `p`.
  have : Fact p.Prime := ⟨hp⟩
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  have : CharP D p := charP_of_injective_algebraMap (algebraMap k D).injective p
  refine isSeparable_of_mem_adjoin_pow p hint ?_
  set E₁ : IntermediateField k Ω := B ⊔ k⟮θ ^ p⟯ with hE₁
  set M := henselization W.valuation E₁ with hMdef
  have hMh := isHenselizationIn_henselization W.valuation E₁
  -- The distance of `θ` to `M` is at least `v(y₀)`.
  have hρ : ∀ α : Ω, IsAlgebraic B α → W.valuation y₀ ≤ W.valuation (θ - α) := fun α hα => by
    obtain ⟨a, ha, hle⟩ := IsCoordinateOver.exists_le hB h hα
    exact (hdist a ha).trans hle
  have hfar : ∀ u ∈ M, W.valuation y₀ ≤ W.valuation (θ - u) := fun u hu =>
    le_valuation_sub_of_mem_henselization
      (fun c hc => le_valuation_sub_of_mem_sup_adjoin_pow p hρ hc) hdense hu
  have hθ'M : θ' ∉ M := fun hm => by
    have h1 := hfar θ' hm
    rw [Valuation.map_sub_swap] at h1
    exact absurd hclose (not_lt.2 h1)
  have hθpM : θ ^ p ∈ M :=
    hMh.le ((le_sup_right : k⟮θ ^ p⟯ ≤ E₁) (mem_adjoin_simple_self k (θ ^ p)))
  have hBM : B ≤ M := le_sup_left.trans hMh.le
  -- `M(θ)` is henselian, so it contains `L` and `θ'`.
  have hθalgM : IsAlgebraic M θ :=
    isAlgebraic_of_aeval_eq_mem (X ^ p : k[X]) (by rw [natDegree_X_pow]; exact hp.pos) hθpM
      (by rw [aeval_X_pow])
  have hH : IsHenselianIn W.valuation (M ⊔ k⟮θ⟯) :=
    isHenselianIn_sup_adjoin W.valuation hMh.isHenselianIn hθalgM
  have hLH : L ≤ M ⊔ k⟮θ⟯ := by
    rw [← h.henselization_eq]
    exact (isHenselizationIn_henselization W.valuation _).le_of_isHenselianIn _ hH
      (sup_le (hBM.trans le_sup_left) le_sup_right)
  have hθ'Mθ : θ' ∈ M⟮θ⟯ := by
    have h1 := hLH hθ'L
    rwa [← restrictScalars_adjoin_eq_sup, mem_restrictScalars] at h1
  -- The degree `p` gives `θ ∈ M(θ')`.
  have hθMθ' : θ ∈ M⟮θ'⟯ := by
    refine mem_adjoin_simple_of_mem_adjoin_simple p ⟨θ ^ p, hθpM⟩ rfl hθ'Mθ fun hb => hθ'M ?_
    obtain ⟨m, hm⟩ := mem_bot.1 hb
    rw [← hm]
    exact m.2
  -- `D₀(θ^p)` is henselian, so it contains `M`.
  have hH' : IsHenselianIn W.valuation (D ⊔ k⟮θ ^ p⟯) :=
    isHenselianIn_sup_adjoin W.valuation hDh.isHenselianIn (hθalg.pow p)
  have hMD : M ≤ D ⊔ k⟮θ ^ p⟯ := hMh.le_of_isHenselianIn _ hH' (sup_le_sup_right hBD _)
  have h1 : θ ∈ M ⊔ k⟮θ'⟯ := by
    rw [← restrictScalars_adjoin_eq_sup, mem_restrictScalars]
    exact hθMθ'
  have h2 : M ⊔ k⟮θ'⟯ ≤ D ⊔ k⟮θ ^ p⟯ :=
    sup_le hMD (adjoin_simple_le_iff.2 ((le_sup_left : D ≤ D ⊔ k⟮θ ^ p⟯) hθ'D))
  have h3 := h2 h1
  rwa [← restrictScalars_adjoin_eq_sup, mem_restrictScalars] at h3

/-- **Perturbation over an algebraically maximal base** (Volume 9, Lemma 5.4.3 of the handbook, with Lemma 4.5.18). Let `k` have the characteristic `p`, let `B` be algebraically maximal, and let each intermediate field of `Ω/k` be dense in its henselization. Let `θ` be a coordinate of `L` over `B`, and let `θ' ∈ L` with `v(θ' - θ) < v(y₀) ≤ v(θ - b)` for each `b ∈ B`. Then `θ'` is a coordinate of `L` over `B`, with the same distance to `B`. -/
theorem IsCoordinateOver.of_perturbation (p : ℕ) [CharP k p]
    (hB : IsAlgebraicallyMaximalIn B W.valuation)
    (hD : ∀ (F : IntermediateField k Ω) (z y : Ω), z ∈ henselization W.valuation F → y ≠ 0 →
      ∃ c ∈ F, W.valuation (z - c) < W.valuation y)
    (h : IsCoordinateOver W B L θ) {θ' y₀ : Ω} (hθ'L : θ' ∈ L) (hy₀ : y₀ ≠ 0)
    (hdist : ∀ b ∈ B, W.valuation y₀ ≤ W.valuation (θ - b))
    (hclose : W.valuation (θ' - θ) < W.valuation y₀) : IsCoordinateOver W B L θ' := by
  have hθ'h : θ' ∈ henselization W.valuation (B ⊔ k⟮θ⟯) := by
    rw [h.henselization_eq]
    exact hθ'L
  have hθD := IsCoordinateOver.mem_henselization_of_perturbation hB h hy₀ hdist hclose
    (fun y hy => hD _ θ' y hθ'h hy)
    (IsCoordinateOver.isSeparable_of_perturbation p hB h hθ'L hdist hclose
      (fun u hu => hD _ u y₀ hu hy₀))
  refine ⟨IsCoordinateOver.transcendental_of_perturbation hB h hdist hclose, ?_, h.value,
    h.residue, ⟨y₀, hy₀, fun b hb => ?_⟩⟩
  · -- The henselization.
    have hDh := isHenselizationIn_henselization W.valuation (B ⊔ k⟮θ'⟯)
    have hLh : IsHenselianIn W.valuation L := by
      rw [← h.henselization_eq]
      exact (isHenselizationIn_henselization W.valuation _).isHenselianIn
    refine le_antisymm (hDh.le_of_isHenselianIn L hLh
      (sup_le (IsCoordinateOver.base_le h) (adjoin_simple_le_iff.2 hθ'L))) ?_
    rw [← h.henselization_eq]
    exact (isHenselizationIn_henselization W.valuation _).le_of_isHenselianIn _
      hDh.isHenselianIn (sup_le (le_sup_left.trans hDh.le) (adjoin_simple_le_iff.2 hθD))
  · -- The distance.
    have h1 := hdist b hb
    have e : θ' - b = (θ - b) + (θ' - θ) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (hclose.trans_le h1)]
    exact h1

end Coordinate

/-! ### The hypothesis of Target T2 -/

section Main

variable {p r : ℕ}

/-- **The union base is algebraically maximal** (Volume 9, Lemma 5.4.1, part 3 of the handbook, from Theorem 5.2.6 or Theorem 5.11.3). In the setting of Section 5.4, let the values of `x_1, ..., x_r` be independent modulo `p`, and let `φ` be the monomials of Lemma 3.55.11. Then the union base `B = h(k(x^G))` is algebraically maximal in `Ω`: each immediate algebraic extension of `B` in `Ω` is `B`. This is the kernel K1 of Target T2. The handbook proves that `B` is defectless, and a henselian defectless field is algebraically maximal. -/
def UnionBaseMaximal (p r : ℕ) : Prop :=
  ∀ (k K Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K] [Field Ω]
    [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K] (W : ValuationSubring Ω),
    IsT2Setting r k K Ω V W → ∀ (g : Fin r → Additive V.ValueGroupˣ) (x : Fin r → K)
      (φ : V.ValueGroupˣ →* Ωˣ), IsMonomialData p V g x → IsMonomialMap k K V W g x φ →
        IsAlgebraicallyMaximalIn (unionBase k W φ) W.valuation

/-- **Perturbation over the union base** (Volume 9, Lemma 5.4.3 of the handbook). The algebraic maximality of the union base (`UnionBaseMaximal`, Lemma 5.4.1, part 3) gives `Singularity.T2Assembly.Perturbation p r`. The density of Lemma 4.5.1 is `Singularity.T2Assembly.exists_valuation_sub_lt`. -/
theorem perturbation_of_unionBaseMaximal (hM : UnionBaseMaximal.{u} p r) :
    T2Assembly.Perturbation.{u} p r := by
  intro k K Ω _ _ _ _ _ _ _ _ _ _ _ V _ _ W hS g x φ L θ θ' y₀ hMd hφ h hθ'L hy₀ hdist hclose
  exact IsCoordinateOver.of_perturbation p (hM k K Ω V W hS g x φ hMd hφ)
    (fun F _ _ hz hy => T2Assembly.exists_valuation_sub_lt hS F hz hy) h hθ'L hy₀ hdist hclose

end Main

end T2Perturbation

end Singularity
