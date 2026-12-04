/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3PerturbIndependent
import Singularity.Valuation.T1HenselizationDense
import Singularity.Valuation.T1HenselInvariance

/-!
# The rigidity step of the perturbation of generators

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box B3 of the proof tree. It proves the rigidity step of Theorem 3.52.6 (the perturbation of generators) of Volume 9 of the handbook: let `L = h(k(ζ))` and `M = h(k(ζ'))`, where `ζ'` is a small perturbation of `ζ` inside `L`. If each `ζ_j` is separable over `M`, then each `ζ_j` lies in `M`.

## Main results

* `Singularity.T3PerturbRigid.prod_valuation_pow_le_mul`: if `v (u_i) ≤ r * v (c_i)` for each `i`, with `r ≤ 1`, and `α ≠ 0`, then `Π_i v (u_i) ^ α_i ≤ r * Π_i v (c_i) ^ α_i`.
* `Singularity.T3PerturbRigid.valuation_aeval_add_sub_le`: the first order bound on the polynomials. Let `c` be an analytic bound for `ζ`, and let `v (u_i) ≤ r * v (c_i)` for each `i`, with `r ≤ 1`. Then `v (P(ζ + u) - P(ζ)) ≤ r * v (P(ζ))`.
* `Singularity.T3PerturbRigid.valuation_div_sub_le`: the same first order bound for the quotients `P(ζ) / Q(ζ)`, the elements of `E = k(ζ)`.
* `Singularity.T3PerturbRigid.valuation_algHom_apply`: an embedding over a henselian field keeps the values of separable elements.
* `Singularity.T3PerturbRigid.exists_algHom_aeval_eq`: an embedding over a field that contains `k` sends `P(ζ)` to `P(σ(ζ))`.
* `Singularity.T3PerturbRigid.mem_henselization_of_isSeparable`: the rigidity step of Theorem 3.52.6. Let `ζ` be algebraically independent over `k`, let `W` have rank one, let `c` be an analytic bound for `ζ`, let `ζ'_i ∈ L` with `v (ζ'_i - ζ_i) < v (c_i)`, and let each `ζ_j` be separable over `M`. Then each `ζ_j` lies in `M`.

## The proof

Let `v` be the valuation of `W`, and let `z_i = ζ'_i - ζ_i`. The field `M` is henselian, and `M ≤ L`. Suppose that `ζ_j ∉ M`. Then `ζ_j` has a conjugate `θ ≠ ζ_j` over `M`, and there is an embedding `σ : M(ζ) → Ω` over `M` with `σ(ζ_j) = θ`. Conjugates over the henselian field `M` have the same values (`Singularity.valuation_aeval_eq_of_isConjRoot`), so `v (σ x) = v (x)` for each `x ∈ M(ζ)`.

The embedding `σ` fixes each `ζ'_i`. Let `u_l = σ(ζ_l) - ζ_l = z_l - σ(z_l)`. Then `v (u_l) ≤ v (z_l) < v (c_l)`, and `u_j ≠ 0`. Let `r` be the largest of the ratios `v (u_l) / v (c_l)`, taken at an index `l₀`. Then `0 < r < 1`.

The value group has rank one, so `E = k(ζ)` is dense in `L` (`Singularity.exists_valuation_sub_lt_of_mem_henselization`). Take `e_i ∈ E` with `v (z_i - e_i) < r * v (c_i)`. Then `v (e_i) < v (c_i)`. Write `e_i = P(ζ) / Q(ζ)`. The embedding `σ` is a homomorphism of `k`-algebras, so `σ(e_i) = P(ζ + u) / Q(ζ + u)`. The Taylor expansion and the analytic bound give `v (σ(e_i) - e_i) ≤ r * v (e_i) < r * v (c_i)`. Now `u_i = (z_i - e_i) - σ(z_i - e_i) + (e_i - σ(e_i))`, so `v (u_i) < r * v (c_i)` for each `i`. At `i = l₀` this says `v (u_{l₀}) < v (u_{l₀})`, a contradiction. So `ζ_j ∈ M`.

## The scope

* The separability of each `ζ_j` over `M` is a hypothesis here. In characteristic zero it is automatic. The remaining steps of Theorem 3.52.6 are not proved here, so `T3QuotedInputs.PerturbationOfGenerators` stays a named hypothesis.
* The bound is used only on `E = k(ζ)`, through `T3QuotedInputs.IsAnalyticBound`. No completion and no bound on `L` are used.
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it.

## References

* The handbook, Volume 9, Section 3.52: Definition 3.52.3, Lemma 3.52.5 and Theorem 3.52.6.
* The handbook, Volume 9, Lemma 4.5.1 (the density of a field in its henselization).
-/

open MvPolynomial IntermediateField

namespace Singularity

namespace T3PerturbRigid

open T3DistanceBound T3QuotedInputs T3PerturbIndependent

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]

/-- A bound for the monomials of positive degree. If `v (u_i) ≤ r * v (c_i)` for each `i`, with `r ≤ 1`, and `α ≠ 0`, then `Π_i v (u_i) ^ α_i ≤ r * Π_i v (c_i) ^ α_i`. -/
theorem prod_valuation_pow_le_mul {n : ℕ} (W : ValuationSubring Ω) {c u : Fin (n + 1) → Ω}
    {r : W.ValueGroup} (hr : r ≤ 1) (hu : ∀ i, W.valuation (u i) ≤ r * W.valuation (c i))
    {α : Fin (n + 1) →₀ ℕ} (hα : α ≠ 0) :
    ∏ i, W.valuation (u i) ^ α i ≤ r * ∏ i, W.valuation (c i) ^ α i := by
  obtain ⟨j, hj⟩ : ∃ j, α j ≠ 0 := by
    by_contra h
    push Not at h
    exact hα (Finsupp.ext h)
  have huc : ∀ i, W.valuation (u i) ≤ W.valuation (c i) := fun i =>
    (hu i).trans (mul_le_of_le_one_left' hr)
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase _ (fun i => W.valuation (c i) ^ α i) (Finset.mem_univ j), ← mul_assoc]
  refine mul_le_mul' ?_ (Finset.prod_le_prod fun i _ => pow_le_pow_left₀ zero_le (huc i) _)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hj
  rw [hm, pow_succ, pow_succ, mul_left_comm]
  exact mul_le_mul' (pow_le_pow_left₀ zero_le (huc j) m) (hu j)

/-- **The first order bound on the polynomials** (Volume 9, the proof of Theorem 3.52.6 of the handbook). Let `c` be an analytic bound for `ζ`, and let `v (u_i) ≤ r * v (c_i)` for each `i`, with `r ≤ 1`. Then `v (P(ζ + u) - P(ζ)) ≤ r * v (P(ζ))` for each polynomial `P` over `k`. -/
theorem valuation_aeval_add_sub_le {n : ℕ} (W : ValuationSubring Ω) {ζ c u : Fin (n + 1) → Ω}
    (hb : IsAnalyticBound k W ζ c) {r : W.ValueGroup} (hr : r ≤ 1)
    (hu : ∀ i, W.valuation (u i) ≤ r * W.valuation (c i)) (P : MvPolynomial (Fin (n + 1)) k) :
    W.valuation (aeval (fun i => ζ i + u i) P - aeval ζ P) ≤ r * W.valuation (aeval ζ P) := by
  classical
  obtain ⟨T, hT, hbd⟩ := hb
  set Q : MvPolynomial (Fin (n + 1)) Ω := aeval (fun i => C (ζ i) + X i) P
  have hsplit : aeval (fun i => ζ i + u i) P - aeval ζ P =
      ∑ α ∈ Q.support.erase 0, aeval ζ (hasse α P) * ∏ i, u i ^ α i := by
    rw [aeval_add_eq_sum]
    by_cases h0 : (0 : Fin (n + 1) →₀ ℕ) ∈ Q.support
    · rw [← Finset.add_sum_erase _ _ h0, hasse_zero]
      simp
    · have hP0 : aeval ζ P = 0 := by
        rw [MvPolynomial.notMem_support_iff, coeff_aeval_shift, hasse_zero] at h0
        exact h0
      rw [hP0, sub_zero, Finset.erase_eq_of_notMem h0]
  rw [hsplit]
  refine Valuation.map_sum_le _ fun α hα => ?_
  have hα0 : α ≠ 0 := Finset.ne_of_mem_erase hα
  have hg := hbd (aeval (gen k ζ) P) α
  rw [coeff_taylor_apply_aeval T hT, coe_aeval_gen] at hg
  rw [map_mul, map_prod]
  simp only [map_pow]
  calc W.valuation (aeval ζ (hasse α P)) * ∏ i, W.valuation (u i) ^ α i
      ≤ W.valuation (aeval ζ (hasse α P)) * (r * ∏ i, W.valuation (c i) ^ α i) :=
        mul_le_mul' le_rfl (prod_valuation_pow_le_mul W hr hu hα0)
    _ = r * (W.valuation (aeval ζ (hasse α P)) * ∏ i, W.valuation (c i) ^ α i) :=
        mul_left_comm _ _ _
    _ ≤ r * W.valuation (aeval ζ P) := mul_le_mul' le_rfl hg

/-- **The first order bound on `E = k(ζ)`** (Volume 9, the proof of Theorem 3.52.6 of the handbook). Let `c` be an analytic bound for `ζ`, and let `v (u_i) ≤ r * v (c_i)` and `v (u_i) < v (c_i)` for each `i`, with `r ≤ 1`. Then the element `e = P(ζ) / Q(ζ)` of `E` with `Q(ζ) ≠ 0` satisfies `v (P(ζ + u) / Q(ζ + u) - e) ≤ r * v (e)`. -/
theorem valuation_div_sub_le {n : ℕ} (W : ValuationSubring Ω) {ζ c u : Fin (n + 1) → Ω}
    (hb : IsAnalyticBound k W ζ c) {r : W.ValueGroup} (hr : r ≤ 1)
    (hu : ∀ i, W.valuation (u i) ≤ r * W.valuation (c i))
    (huc : ∀ i, W.valuation (u i) < W.valuation (c i))
    (P Q : MvPolynomial (Fin (n + 1)) k) (hQ : aeval ζ Q ≠ 0) :
    W.valuation (aeval (fun i => ζ i + u i) P / aeval (fun i => ζ i + u i) Q -
      aeval ζ P / aeval ζ Q) ≤ r * W.valuation (aeval ζ P / aeval ζ Q) := by
  have hA := valuation_aeval_add_sub_le W hb hr hu P
  have hB := valuation_aeval_add_sub_le W hb hr hu Q
  have hvb := valuation_aeval_add_eq W hb huc Q hQ
  set a := aeval ζ P
  set a' := aeval (fun i => ζ i + u i) P
  set b := aeval ζ Q
  set b' := aeval (fun i => ζ i + u i) Q
  have hvb0 : W.valuation b ≠ 0 := (Valuation.ne_zero_iff _).2 hQ
  have hb' : b' ≠ 0 := (Valuation.ne_zero_iff _).1 (by rw [hvb]; exact hvb0)
  have e : a' / b' - a / b = ((a' - a) * b - a * (b' - b)) / (b' * b) := by
    field_simp
    ring
  rw [e, map_div₀, map_mul, hvb, map_div₀, div_le_iff₀ (zero_lt_iff.2 (mul_ne_zero hvb0 hvb0))]
  have h1 : r * (W.valuation a / W.valuation b) * (W.valuation b * W.valuation b) =
      r * W.valuation a * W.valuation b := by
    rw [mul_assoc, ← mul_assoc (W.valuation a / W.valuation b), div_mul_cancel₀ _ hvb0,
      ← mul_assoc]
  rw [h1]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · rw [map_mul]
    exact mul_le_mul' hA le_rfl
  · rw [map_mul, mul_comm r, mul_assoc]
    exact mul_le_mul' le_rfl hB

/-- **An embedding over a henselian field keeps the values** (Volume 9, the proof of Theorem 3.52.6 of the handbook). Let the valuation ring `W ∩ K` of `K` be henselian, let `F` be an intermediate field of `Ω / K`, and let `σ : F → Ω` be a homomorphism of `K`-algebras. Then `v (σ x) = v (x)` for each `x ∈ F` that is separable over `K`. -/
theorem valuation_algHom_apply [IsAlgClosed Ω] (W : ValuationSubring Ω) {K : Type*} [Field K]
    [Algebra K Ω] [HenselianLocalRing (W.valuation.valuationSubring.comap (algebraMap K Ω))]
    {F : IntermediateField K Ω} (σ : F →ₐ[K] Ω) (x : F) (hx : IsSeparable K (x : Ω)) :
    W.valuation (σ x) = W.valuation (x : Ω) := by
  have hc : IsConjRoot K (x : Ω) (σ x) := by
    change minpoly K (x : Ω) = minpoly K (σ x)
    rw [minpoly.algHom_eq σ σ.toRingHom.injective x]
    exact minpoly.algHom_eq F.val Subtype.val_injective x
  have h := valuation_aeval_eq_of_isConjRoot W.valuation hx (IsAlgClosed.splits _) hc
    Polynomial.X
  simpa only [Polynomial.aeval_X] using h

/-- **An embedding sends `P(ζ)` to `P(σ(ζ))`.** Let `K` be a field over `k`, let `F` be an intermediate field of `Ω / K` that contains each `ζ_l`, and let `σ : F → Ω` be a homomorphism of `K`-algebras. Then `P(ζ) ∈ F` and `σ(P(ζ)) = P(σ(ζ))` for each polynomial `P` over `k`. -/
theorem exists_algHom_aeval_eq {K : Type*} [Field K] [Algebra K Ω] [Algebra k K]
    [IsScalarTower k K Ω] {F : IntermediateField K Ω} (σ : F →ₐ[K] Ω) {ι : Type*}
    {ζ : ι → Ω} (hζ : ∀ l, ζ l ∈ F) (P : MvPolynomial ι k) :
    ∃ h : aeval ζ P ∈ F, σ ⟨aeval ζ P, h⟩ = aeval (fun l => σ ⟨ζ l, hζ l⟩) P := by
  set ζF : ι → F := fun l => ⟨ζ l, hζ l⟩
  have h1 : ((aeval ζF P : F) : Ω) = aeval ζ P :=
    MvPolynomial.comp_aeval_apply ζF ((F.val).restrictScalars k) P
  refine ⟨h1 ▸ (aeval ζF P).2, ?_⟩
  have h2 : (⟨aeval ζ P, h1 ▸ (aeval ζF P).2⟩ : F) = aeval ζF P := Subtype.ext h1.symm
  rw [h2]
  exact MvPolynomial.comp_aeval_apply ζF (σ.restrictScalars k) P

/-- **The rigidity step of the perturbation of generators** (Volume 9, Theorem 3.52.6 of the handbook, the proof of `h(k(ζ')) = h(k(ζ))`). Let `ζ` be algebraically independent over `k`, let `W` have rank one, and let `c` be an analytic bound for `ζ`. Let `L = h(k(ζ))` and `M = h(k(ζ'))`, let `ζ'_i ∈ L` with `v (ζ'_i - ζ_i) < v (c_i)` for each `i`, and let each `ζ_j` be separable over `M`. Then each `ζ_j` lies in `M`. -/
theorem mem_henselization_of_isSeparable [IsAlgClosed Ω] (W : ValuationSubring Ω)
    (hW : ringKrullDim W = 1) {n : ℕ} {ζ c ζ' : Fin (n + 1) → Ω}
    (hζ : AlgebraicIndependent k ζ) (hb : IsAnalyticBound k W ζ c)
    (hL : ∀ i, ζ' i ∈ henselization W.valuation (adjoin k (Set.range ζ)))
    (hc : ∀ i, W.valuation (ζ' i - ζ i) < W.valuation (c i))
    (hsep : ∀ j, IsSeparable (henselization W.valuation (adjoin k (Set.range ζ'))) (ζ j))
    (j : Fin (n + 1)) :
    ζ j ∈ henselization W.valuation (adjoin k (Set.range ζ')) := by
  classical
  set M := henselization W.valuation (adjoin k (Set.range ζ')) with hM
  have hMh := isHenselizationIn_henselization W.valuation (adjoin k (Set.range ζ'))
  have : HenselianLocalRing (W.valuation.valuationSubring.comap (algebraMap M Ω)) :=
    hMh.isHenselianIn
  have hLh := isHenselizationIn_henselization W.valuation (adjoin k (Set.range ζ))
  have hζ'M : ∀ i, ζ' i ∈ M := fun i => hMh.le (subset_adjoin k _ ⟨i, rfl⟩)
  have hzL : ∀ i, ζ' i - ζ i ∈ henselization W.valuation (adjoin k (Set.range ζ)) := fun i =>
    sub_mem (hL i) (hLh.le (subset_adjoin k _ ⟨i, rfl⟩))
  have harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 →
      ∃ m : ℕ, W.valuation e ^ m < W.valuation y :=
    fun e y he hy => exists_valuation_pow_lt_of_ringKrullDim_eq_one W hW he hy
  by_contra hj
  -- A conjugate `θ ≠ ζ_j` over `M`.
  have hbot : ζ j ∉ (⊥ : Subalgebra M Ω) := fun hmem => by
    obtain ⟨d, hd⟩ := Algebra.mem_bot.1 hmem
    apply hj
    rw [← hd]
    exact d.2
  obtain ⟨θ, hne, hconj⟩ :=
    (notMem_iff_exists_ne_and_isConjRoot (hsep j) (IsAlgClosed.splits _)).1 hbot
  -- The field `F = M(ζ)` and an embedding `σ : F → Ω` over `M` with `σ(ζ_j) = θ`.
  set F := IntermediateField.adjoin M (Set.range ζ) with hF
  have hζF : ∀ l, ζ l ∈ F := fun l => subset_adjoin M _ ⟨l, rfl⟩
  obtain ⟨σ, hσ⟩ := IntermediateField.exists_algHom_adjoin_of_splits_of_aeval (K := Ω)
    (S := Set.range ζ) (by
      rintro _ ⟨l, rfl⟩
      exact ⟨(hsep l).isIntegral, IsAlgClosed.splits _⟩) (hζF j) hconj.aeval_eq_zero
  have hsepF : Algebra.IsSeparable M F :=
    (isSeparable_adjoin_iff_isSeparable M Ω).2 (by
      rintro _ ⟨l, rfl⟩
      exact hsep l)
  have hv : ∀ x : F, W.valuation (σ x) = W.valuation (x : Ω) := fun x =>
    valuation_algHom_apply W σ x
      ((Algebra.IsSeparable.isSeparable M x).map F.val Subtype.val_injective)
  -- The displacement `u_l = σ(ζ_l) - ζ_l`.
  obtain ⟨u, hu⟩ : ∃ u : Fin (n + 1) → Ω, ∀ l, u l = σ ⟨ζ l, hζF l⟩ - ζ l := ⟨_, fun l => rfl⟩
  have hzF : ∀ l, ζ' l - ζ l ∈ F := fun l =>
    sub_mem (F.algebraMap_mem ⟨ζ' l, hζ'M l⟩) (hζF l)
  have hu_eq : ∀ l, u l = (ζ' l - ζ l) - σ ⟨ζ' l - ζ l, hzF l⟩ := by
    intro l
    have h1 : (⟨ζ' l - ζ l, hzF l⟩ : F) = algebraMap M F ⟨ζ' l, hζ'M l⟩ - ⟨ζ l, hζF l⟩ := rfl
    rw [h1, map_sub, σ.commutes, hu l]
    change _ = ζ' l - ζ l - (ζ' l - _)
    ring
  have hvu : ∀ l, W.valuation (u l) < W.valuation (c l) := by
    intro l
    rw [hu_eq]
    refine (Valuation.map_sub _ _ _).trans_lt (max_lt (hc l) ?_)
    rw [hv]
    exact hc l
  have hc0 : ∀ l, W.valuation (c l) ≠ 0 := fun l => (lt_of_le_of_lt zero_le (hvu l)).ne'
  have hc0' : ∀ l, c l ≠ 0 := fun l h => hc0 l (by rw [h, map_zero])
  have huj : u j ≠ 0 := by
    rw [hu, hσ]
    exact sub_ne_zero.2 hne.symm
  -- The largest ratio `r = v(u_{l₀}) / v(c_{l₀})`.
  obtain ⟨l0, hl0⟩ := Finite.exists_max fun l => W.valuation (u l) / W.valuation (c l)
  obtain ⟨r, hr⟩ : ∃ r : W.ValueGroup, r = W.valuation (u l0) / W.valuation (c l0) := ⟨_, rfl⟩
  have hr1 : r ≤ 1 := by
    rw [hr]
    exact (div_le_one₀ (zero_lt_iff.2 (hc0 l0))).2 (hvu l0).le
  have hur : ∀ l, W.valuation (u l) ≤ r * W.valuation (c l) := fun l => by
    have h1 : W.valuation (u l) / W.valuation (c l) ≤ r := by
      rw [hr]
      exact hl0 l
    exact (div_le_iff₀ (zero_lt_iff.2 (hc0 l))).1 h1
  have hr0 : r ≠ 0 := by
    intro h0
    have h1 := hur j
    rw [h0, zero_mul] at h1
    exact huj ((Valuation.zero_iff _).1 (le_antisymm h1 zero_le))
  have hul0 : u l0 ≠ 0 := by
    intro h
    apply hr0
    rw [hr, h, map_zero, zero_div]
  -- Approximations `e_i ∈ E` of `z_i` with `v(z_i - e_i) < r * v(c_i)`.
  have happrox : ∀ i, ∃ e ∈ adjoin k (Set.range ζ),
      W.valuation ((ζ' i - ζ i) - e) < r * W.valuation (c i) := by
    intro i
    have hy : u l0 * c i / c l0 ≠ 0 := div_ne_zero (mul_ne_zero hul0 (hc0' i)) (hc0' l0)
    obtain ⟨e, he, hlt⟩ := exists_valuation_sub_lt_of_mem_henselization W harch
      (adjoin k (Set.range ζ)) (hzL i) hy
    refine ⟨e, he, hlt.trans_eq ?_⟩
    rw [map_div₀, map_mul, hr]
    exact mul_div_right_comm _ _ _
  choose e he hez using happrox
  have hrep : ∀ i, ∃ P Q : MvPolynomial (Fin (n + 1)) k,
      aeval ζ Q ≠ 0 ∧ e i = aeval ζ P / aeval ζ Q := fun i => by
    obtain ⟨P, Q, hQ, hPQ, -⟩ := exists_taylor_eq hζ ⟨e i, he i⟩
    exact ⟨P, Q, hQ, hPQ⟩
  choose P Q hQ hPQ using hrep
  have hpol : ∀ R : MvPolynomial (Fin (n + 1)) k, ∃ h : aeval ζ R ∈ F,
      σ ⟨aeval ζ R, h⟩ = aeval (fun l => ζ l + u l) R := fun R => by
    obtain ⟨h, h'⟩ := exists_algHom_aeval_eq σ hζF R
    have hf : (fun l => σ ⟨ζ l, hζF l⟩) = fun l => ζ l + u l := funext fun l => by
      rw [hu l]
      exact (add_sub_cancel _ _).symm
    rw [hf] at h'
    exact ⟨h, h'⟩
  choose hpolF hpolσ using hpol
  have heF : ∀ i, e i ∈ F := fun i => by
    rw [hPQ i]
    exact div_mem (hpolF _) (hpolF _)
  have hσe : ∀ i, σ ⟨e i, heF i⟩ =
      aeval (fun l => ζ l + u l) (P i) / aeval (fun l => ζ l + u l) (Q i) := fun i => by
    have h1 : (⟨e i, heF i⟩ : F) = ⟨aeval ζ (P i), hpolF _⟩ / ⟨aeval ζ (Q i), hpolF _⟩ :=
      Subtype.ext (by rw [IntermediateField.coe_div]; exact hPQ i)
    rw [h1, map_div₀, hpolσ, hpolσ]
  -- The key bound `v(u_i) < r * v(c_i)`.
  have hlt : ∀ i, W.valuation (u i) < r * W.valuation (c i) := by
    intro i
    have hd := valuation_div_sub_le W hb hr1 hur hvu (P i) (Q i) (hQ i)
    rw [← hσe, ← hPQ] at hd
    have hve : W.valuation (e i) < W.valuation (c i) := by
      have h1 : e i = (ζ' i - ζ i) - ((ζ' i - ζ i) - e i) := by ring
      rw [h1]
      exact (Valuation.map_sub _ _ _).trans_lt
        (max_lt (hc i) ((hez i).trans_le (mul_le_of_le_one_left' hr1)))
    have hzeF : ζ' i - ζ i - e i ∈ F := sub_mem (hzF i) (heF i)
    have hσze : σ ⟨ζ' i - ζ i - e i, hzeF⟩ = σ ⟨ζ' i - ζ i, hzF i⟩ - σ ⟨e i, heF i⟩ := by
      rw [← map_sub]
      rfl
    have hdecomp : u i = ((ζ' i - ζ i - e i) - σ ⟨ζ' i - ζ i - e i, hzeF⟩) +
        (e i - σ ⟨e i, heF i⟩) := by
      rw [hσze, hu_eq i]
      ring
    rw [hdecomp]
    refine (Valuation.map_add _ _ _).trans_lt (max_lt ?_ ?_)
    · refine (Valuation.map_sub _ _ _).trans_lt (max_lt (hez i) ?_)
      rw [hv]
      exact hez i
    · rw [Valuation.map_sub_swap]
      calc W.valuation (σ ⟨e i, heF i⟩ - e i) ≤ r * W.valuation (e i) := hd
        _ < r * W.valuation (c i) := (mul_lt_mul_iff_of_pos_left (zero_lt_iff.2 hr0)).2 hve
  have h := hlt l0
  rw [hr, div_mul_cancel₀ _ (hc0 l0)] at h
  exact lt_irrefl _ h

end T3PerturbRigid

end Singularity
