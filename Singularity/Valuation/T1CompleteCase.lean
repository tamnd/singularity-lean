/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T1DescentAssembly
import Singularity.Valuation.KaplanskyAlgebraic
import Singularity.Valuation.ExtensionComparable

/-!
# The complete case of the descent for Target T1

This file is part of the Lean proof of Target T1 (milestone S10). The file `Singularity/Valuation/T1DescentAssembly.lean` states the hypothesis `Singularity.T1DescentAssembly.CompleteCase` (Volume 9, Proposition 3.55.3, part 2 of the handbook). This file proves it from two smaller hypotheses: the density `Singularity.T1DescentAssembly.HenselizationDense` and the algebraic maximality `Singularity.T1CompleteCase.MonomialAlgebraicallyMaximal` of the henselization of `k(x)`.

## The setting

Let `k`, `K`, `V`, `Ω` and `W` be as in `Singularity.T1DescentAssembly.IsT1Setting`. Let the values of `x_1, ..., x_r ∈ K` be a basis of the value group, and let `t ∈ K` be a limit of elements of `k(x)`: for each `y ≠ 0` there is `c ∈ k(x)` with `v(t - c) > v(y)`, in additive notation. Let `K/E` be separable for `E = k(x, t)`. We identify `K` with its image in `Ω`. We write `B = k(x)`, `K_B = B^h`, `N = E^h` and `H = K^h`, all henselizations inside `Ω`.

## Main results

* `Singularity.T1CompleteCase.exists_root_valuation_sub_lt`: the continuity of roots (Lemma 3.55.1).
* `Singularity.T1CompleteCase.mem_adjoin_of_valuation_sub_lt`: Krasner's lemma inside an algebraically closed field `Ω` over a henselian subfield (fact (c) of Section 3.45).
* `Singularity.T1CompleteCase.limits`: the limits of elements of a subfield form a subfield.
* `Singularity.T1CompleteCase.le_henselization_of_isAlgebraicallyMaximalIn`: `K ⊆ E^h`, if `E` is dense in `E^h`, `K` is dense in `K^h`, and `K_B` is algebraically maximal.
* `Singularity.T1CompleteCase.completeCase_of_algebraicallyMaximal`: `HenselizationDense p r` and `MonomialAlgebraicallyMaximal p r` give `CompleteCase p r`.

## The proof

This is the proof of Proposition 3.55.3, part 2, with Lemma 3.55.2 for `B = k(x)` and `M = K^h`.

1. The limits of elements of `B` form a subfield of `K`. It contains `x` and `t`, so `B` is dense in `E`. By the density of `E` in `N` (fact (M2), the hypothesis `HenselizationDense`), `B` is dense in `N`. The values of `Ω` are compared with the values of `K` by `Singularity.exists_pow_valuation_eq_algebraMap`, because `Ω/K` is algebraic.
2. The field `K` is dense in `H` (`HenselizationDense`). Each value of `K` is the value of a Laurent monomial in `x`, and the residue field of `K` is `k`. So each value of `H` is a value of `B`, and each residue of `H` is a residue of `B`.
3. Let `α ∈ K`, and let `f` be the minimal polynomial of `α` over `N`, of degree `d`. The element `α` is separable over `N`, because `K/E` is separable. Let `ρ` be smaller than the distances from `α` to its other conjugates. Approximate the coefficients of `f` by elements `b_i ∈ B`, and let `g = X^d + Σ b_i X^i`. By the continuity of roots, `g` has a root `β` with `w(α - β) < ρ`, in multiplicative notation. By Krasner's lemma, `α ∈ N(β)`. Since `[N(β) : N] ≤ d = [N(α) : N]`, we get `N(β) = N(α) ⊆ H`.
4. The extension `K_B(β)/K_B` is algebraic, and it is immediate by step 2, because `K_B(β) ⊆ H`. The field `K_B` is algebraically maximal (`MonomialAlgebraicallyMaximal`). So `β ∈ K_B ⊆ N`, and `α ∈ N(β) = N`.

The algebraic independence of `x, t` is not used.

## What is not proved

* `HenselizationDense p r` (Lemma 4.5.1 and fact (M2) of Section 3.55) is a hypothesis. It is proved in parallel work.
* `MonomialAlgebraicallyMaximal p r` (fact (M1) of Section 3.55, from Volume 5, Corollary 4.5.6) is a hypothesis.
* Target T1 is not proved here. Local uniformization in characteristic `p` in dimension 4 or more is open, and this file does not prove it.

## References

* The handbook, Volume 9, Section 3.55: facts (M1) and (M2), Lemma 3.55.1, Lemma 3.55.2 and Proposition 3.55.3.
* The handbook, Volume 5, Corollary 4.5.6 and Theorem 4.5.24.
* H. Knaf and F.-V. Kuhlmann, Every place admits local uniformization in a finite extension of the function field, Adv. Math. 221 (2009), Theorem 1.5.
-/

open Polynomial IntermediateField IsLocalRing

namespace Singularity

namespace T1CompleteCase

universe u

open T1RationalChart T1LocalUniformization T1DescentAssembly

/-! ### The continuity of roots -/

section Roots

variable {Ω Γ₀ : Type*} [Field Ω] [IsAlgClosed Ω] [LinearOrderedCommGroupWithZero Γ₀]

/-- A monic polynomial `g` over an algebraically closed field with `w(g(α)) < ρ ^ deg g` has a root `β` with `w(α - β) < ρ`. -/
theorem exists_mem_roots_valuation_sub_lt (w : Valuation Ω Γ₀) {g : Polynomial Ω} (hg : g.Monic)
    {α : Ω} {ρ : Γ₀} (h : w (g.eval α) < ρ ^ g.natDegree) :
    ∃ β ∈ g.roots, w (α - β) < ρ := by
  by_contra hne
  push Not at hne
  rw [(IsAlgClosed.splits g).eval_eq_prod_roots, hg.leadingCoeff, one_mul, map_multiset_prod,
    Multiset.map_map] at h
  have hle : ρ ^ Multiset.card (g.roots.map (w ∘ fun β => α - β)) ≤
      (g.roots.map (w ∘ fun β => α - β)).prod := by
    refine Multiset.pow_card_le_prod fun a ha => ?_
    obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.1 ha
    exact hne β hβ
  rw [Multiset.card_map, IsAlgClosed.card_roots_eq_natDegree] at hle
  exact absurd h (not_lt.2 hle)

/-- **The continuity of roots** (Volume 9, Lemma 3.55.1 of the handbook). Let `f ∈ Ω[X]` be monic of degree `d` with `f(α) = 0`, and let `b_0, ..., b_{d-1} ∈ Ω` with `w((b_i - f_i) α^i) < ρ^d`. Then `g = X^d + Σ b_i X^i` has a root `β` with `w(α - β) < ρ`. The handbook gives the bound `σ = dρ - d min(0, ν(α))` for the coefficients, in additive notation. This bound gives the hypothesis here. -/
theorem exists_root_valuation_sub_lt (w : Valuation Ω Γ₀) {f : Polynomial Ω} (hf : f.Monic) {d : ℕ}
    (hd : f.natDegree = d) {α : Ω} (hα : f.eval α = 0) {ρ : Γ₀} (hρ : ρ ≠ 0) (b : Fin d → Ω)
    (hb : ∀ i : Fin d, w ((b i - f.coeff i) * α ^ (i : ℕ)) < ρ ^ d) :
    ∃ β : Ω, (X ^ d + ∑ i : Fin d, C (b i) * X ^ (i : ℕ)).eval β = 0 ∧ w (α - β) < ρ := by
  set g : Polynomial Ω := X ^ d + ∑ i : Fin d, C (b i) * X ^ (i : ℕ) with hg_def
  have hdeg : (∑ i : Fin d, C (b i) * X ^ (i : ℕ)).degree < (d : WithBot ℕ) :=
    degree_sum_fin_lt _
  have hg : g.Monic := monic_X_pow_add hdeg
  have hgd : g.natDegree = d := by
    rw [hg_def, natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]
  have hfα : α ^ d + ∑ i : Fin d, f.coeff i * α ^ (i : ℕ) = 0 := by
    have e := hf.as_sum
    rw [hd] at e
    rw [e, eval_add, eval_pow, eval_X, eval_finsetSum] at hα
    rw [Fin.sum_univ_eq_sum_range (fun i => f.coeff i * α ^ i) d]
    simpa using hα
  have hgα : g.eval α = ∑ i : Fin d, (b i - f.coeff i) * α ^ (i : ℕ) := by
    have e : g.eval α = α ^ d + ∑ i : Fin d, b i * α ^ (i : ℕ) := by
      simp [hg_def, eval_finsetSum]
    rw [e, ← sub_zero (α ^ d + _), ← hfα]
    simp only [sub_mul, Finset.sum_sub_distrib]
    ring
  have hlt : w (g.eval α) < ρ ^ g.natDegree := by
    rw [hgα, hgd]
    exact Valuation.map_sum_lt w (pow_ne_zero _ hρ) fun i _ => hb i
  obtain ⟨β, hβ, hβα⟩ := exists_mem_roots_valuation_sub_lt w hg hlt
  exact ⟨β, (mem_roots hg.ne_zero).1 hβ, hβα⟩

end Roots

/-! ### Krasner's lemma inside `Ω` -/

section Krasner

variable {N Ω Γ₀ : Type*} [Field N] [Field Ω] [IsAlgClosed Ω] [Algebra N Ω]
  [LinearOrderedCommGroupWithZero Γ₀]

/-- **Krasner's lemma inside `Ω`** (Volume 9, Section 3.45, fact (c) of the handbook). Let `Ω` be algebraically closed with a valuation `w`, and let `N` be a subfield whose valuation ring `w ∩ N` is henselian. Let `α` be separable over `N`, and let `β` be algebraic over `N` with `w(α - β) < w(α - α')` for each conjugate `α' ≠ α` of `α` over `N`, in multiplicative notation. Then `α ∈ N(β)`. The proof is the proof of `Singularity.krasner_of_valuation_invariant`. It uses that conjugates over the henselian field `N(β)` have the same values (`Singularity.valuation_aeval_eq_of_isConjRoot`). This is also Theorem 5.3.4 of Volume 10, Krasner's lemma, with the algebraic closure `K̄` of the henselian field `K = N` taken inside `Ω`. -/
theorem mem_adjoin_of_valuation_sub_lt (w : Valuation Ω Γ₀)
    [HenselianLocalRing (w.valuationSubring.comap (algebraMap N Ω))] {α β : Ω}
    (hα : IsSeparable N α) (hβ : IsAlgebraic N β)
    (h : ∀ α' : Ω, IsConjRoot N α α' → α ≠ α' → w (α - β) < w (α - α')) : α ∈ N⟮β⟯ := by
  have : FiniteDimensional N N⟮β⟯ := adjoin.finiteDimensional hβ.isIntegral
  have : HenselianLocalRing (w.valuationSubring.comap (algebraMap N⟮β⟯ Ω)) :=
    henselianLocalRing_of_isAlgebraic (E := N) (F := N⟮β⟯) w.valuationSubring
  let β' : N⟮β⟯ := AdjoinSimple.gen N β
  have zsep : IsSeparable N⟮β⟯ (α - β) :=
    Field.isSeparable_sub (IsSeparable.tower_top N⟮β⟯ hα) (isSeparable_algebraMap β')
  -- It is enough to show that `α - β ∈ N(β)`.
  suffices hz : α - β ∈ (⊥ : Subalgebra N⟮β⟯ Ω) by
    obtain ⟨a, ha⟩ := Algebra.mem_bot.mp hz
    have hmem : α - β ∈ N⟮β⟯ := by
      rw [← ha]
      exact a.2
    have hsum := add_mem hmem (mem_adjoin_simple_self N β)
    rwa [sub_add_cancel] at hsum
  -- If not, then `α - β` has a conjugate `z' ≠ α - β` over `N(β)`.
  by_contra hz
  obtain ⟨z', hne, h1⟩ :=
    (notMem_iff_exists_ne_and_isConjRoot zsep (IsAlgClosed.splits _)).mp hz
  -- The field `N(β)` is henselian, so `w z' = w (α - β)`.
  have hval : w z' = w (α - β) := by
    simpa using valuation_aeval_eq_of_isConjRoot w zsep (IsAlgClosed.splits _) h1 X
  -- The element `z' + β` is a conjugate of `α` over `N` and it is not `α`.
  have hconj : IsConjRoot N α (z' + β) := by
    apply IsConjRoot.of_isScalarTower (L := N⟮β⟯) hα.isIntegral
    simpa [β'] using IsConjRoot.add_algebraMap β' h1
  have hne' : α ≠ z' + β := by
    intro heq
    apply hne
    rw [heq, add_sub_cancel_right]
  have hlt : w (α - β) < w (α - (z' + β)) := h (z' + β) hconj hne'
  have hle : w (α - (z' + β)) ≤ w (α - β) := by
    have e : α - (z' + β) = α - β - z' := by ring
    rw [e]
    calc w (α - β - z') ≤ max (w (α - β)) (w z') := w.map_sub _ _
      _ = w (α - β) := by rw [hval, max_self]
  exact lt_irrefl _ (lt_of_lt_of_le hlt hle)

end Krasner

/-! ### The values of an algebraic extension -/

/-- Let `Ω/K` be algebraic and let `s ∈ Ω` be nonzero. Then there is `c ∈ K` with `c ≠ 0` and `w(c) ≤ w(s)`, in multiplicative notation. So the values of `K` are coinitial in the values of `Ω`. -/
theorem exists_valuation_algebraMap_le {K Ω Γ₀ : Type*} [Field K] [Field Ω] [Algebra K Ω]
    [Algebra.IsAlgebraic K Ω] [LinearOrderedCommGroupWithZero Γ₀] (w : Valuation Ω Γ₀) {s : Ω}
    (hs : s ≠ 0) : ∃ c : K, c ≠ 0 ∧ w (algebraMap K Ω c) ≤ w s := by
  by_cases h1 : 1 ≤ w s
  · exact ⟨1, one_ne_zero, by rwa [map_one, map_one]⟩
  · push Not at h1
    obtain ⟨n, hn, c, hc⟩ :=
      exists_pow_valuation_eq_algebraMap (K := K) (w := w) hs (Algebra.IsAlgebraic.isAlgebraic s)
    refine ⟨c, ?_, ?_⟩
    · rintro rfl
      rw [map_zero, map_zero, map_pow] at hc
      exact (Valuation.ne_zero_iff w).2 hs ((pow_eq_zero_iff hn.ne').1 hc)
    · rw [← hc, map_pow]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [pow_succ]
      exact mul_le_of_le_one_left' (pow_le_one' h1.le m)

/-! ### Limits of elements of a subfield -/

section Limits

variable {k K Γ₀ : Type*} [Field k] [Field K] [Algebra k K] [LinearOrderedCommGroupWithZero Γ₀]

/-- **The limits of elements of `F`.** The elements `z ∈ K` such that for each `γ ≠ 0` there is `c ∈ F` with `v(z - c) < γ`, in multiplicative notation. They form an intermediate field of `K/k`: sums, products and inverses of limits are limits (Volume 9, proof of Proposition 3.55.3, part 2, hypothesis 2). -/
def limits (v : Valuation K Γ₀) (F : IntermediateField k K) : IntermediateField k K :=
  Subfield.toIntermediateField
    { carrier := {z | ∀ γ : Γ₀, γ ≠ 0 → ∃ c ∈ F, v (z - c) < γ}
      mul_mem' := by
        intro z₁ z₂ h₁ h₂ γ hγ
        set A₁ := max 1 (v z₁)
        set A₂ := max 1 (v z₂)
        have hA₁ : A₁ ≠ 0 := (zero_lt_one.trans_le (le_max_left 1 (v z₁))).ne'
        have hA₂ : A₂ ≠ 0 := (zero_lt_one.trans_le (le_max_left 1 (v z₂))).ne'
        obtain ⟨c₂, hc₂, hlt₂⟩ := h₂ (min (γ / A₁) A₂)
          (lt_min (zero_lt_iff.2 (div_ne_zero hγ hA₁)) (zero_lt_iff.2 hA₂)).ne'
        obtain ⟨c₁, hc₁, hlt₁⟩ := h₁ (γ / A₂) (div_ne_zero hγ hA₂)
        refine ⟨c₁ * c₂, mul_mem hc₁ hc₂, ?_⟩
        have e : z₁ * z₂ - c₁ * c₂ = z₁ * (z₂ - c₂) + c₂ * (z₁ - c₁) := by ring
        rw [e]
        have hc₂v : v c₂ ≤ A₂ := by
          have e' : c₂ = z₂ - (z₂ - c₂) := by ring
          rw [e']
          exact (v.map_sub _ _).trans
            (max_le (le_max_right _ _) (((min_le_right _ _).trans' hlt₂.le)))
        refine (v.map_add _ _).trans_lt (max_lt ?_ ?_)
        · rw [map_mul]
          calc v z₁ * v (z₂ - c₂) ≤ A₁ * v (z₂ - c₂) := by
                gcongr
                exact le_max_right _ _
            _ < A₁ * (γ / A₁) := by
                gcongr
                exacts [zero_lt_iff.2 hA₁, hlt₂.trans_le (min_le_left _ _)]
            _ = γ := mul_div_cancel₀ γ hA₁
        · rw [map_mul]
          calc v c₂ * v (z₁ - c₁) ≤ A₂ * v (z₁ - c₁) := by gcongr
            _ < A₂ * (γ / A₂) := by
                gcongr
                exact zero_lt_iff.2 hA₂
            _ = γ := mul_div_cancel₀ γ hA₂
      one_mem' := fun γ hγ => ⟨1, one_mem F, by rw [sub_self, map_zero]; exact zero_lt_iff.2 hγ⟩
      add_mem' := by
        intro z₁ z₂ h₁ h₂ γ hγ
        obtain ⟨c₁, hc₁, hlt₁⟩ := h₁ γ hγ
        obtain ⟨c₂, hc₂, hlt₂⟩ := h₂ γ hγ
        refine ⟨c₁ + c₂, add_mem hc₁ hc₂, ?_⟩
        have e : z₁ + z₂ - (c₁ + c₂) = (z₁ - c₁) + (z₂ - c₂) := by ring
        rw [e]
        exact (v.map_add _ _).trans_lt (max_lt hlt₁ hlt₂)
      zero_mem' := fun γ hγ => ⟨0, zero_mem F, by rw [sub_self, map_zero]; exact zero_lt_iff.2 hγ⟩
      neg_mem' := by
        intro z h γ hγ
        obtain ⟨c, hc, hlt⟩ := h γ hγ
        refine ⟨-c, neg_mem hc, ?_⟩
        rw [show -z - -c = -(z - c) by ring, Valuation.map_neg]
        exact hlt
      inv_mem' := by
        intro z h γ hγ
        by_cases hz : z = 0
        · refine ⟨0, zero_mem F, ?_⟩
          rw [hz, inv_zero, sub_self, map_zero]
          exact zero_lt_iff.2 hγ
        have hvz : v z ≠ 0 := (Valuation.ne_zero_iff v).2 hz
        obtain ⟨c, hc, hlt⟩ := h (min (γ * v z ^ 2) (v z))
          (lt_min (zero_lt_iff.2 (mul_ne_zero hγ (pow_ne_zero 2 hvz))) (zero_lt_iff.2 hvz)).ne'
        have hcz : v c = v z := by
          apply Valuation.map_eq_of_sub_lt
          exact (Valuation.map_sub_swap v c z).trans_lt (hlt.trans_le (min_le_right _ _))
        have hc0 : c ≠ 0 := by
          intro h0
          rw [h0, map_zero] at hcz
          exact hvz hcz.symm
        refine ⟨c⁻¹, inv_mem hc, ?_⟩
        have e : z⁻¹ - c⁻¹ = (c - z) * (z⁻¹ * c⁻¹) := by
          field_simp
        rw [e, map_mul, map_mul, map_inv₀, map_inv₀, hcz, ← sq, Valuation.map_sub_swap]
        have hpos : 0 < v z ^ 2 := zero_lt_iff.2 (pow_ne_zero _ hvz)
        rw [inv_pow, ← div_eq_mul_inv, div_lt_iff₀ hpos]
        exact hlt.trans_le (min_le_left _ _) }
    (fun a γ hγ => ⟨algebraMap k K a, F.algebraMap_mem a, by
      rw [sub_self, map_zero]
      exact zero_lt_iff.2 hγ⟩)

theorem mem_limits_iff {v : Valuation K Γ₀} {F : IntermediateField k K} {z : K} :
    z ∈ limits v F ↔ ∀ γ : Γ₀, γ ≠ 0 → ∃ c ∈ F, v (z - c) < γ :=
  Iff.rfl

/-- Each element of `F` is a limit of elements of `F`. -/
theorem le_limits (v : Valuation K Γ₀) (F : IntermediateField k K) : F ≤ limits v F :=
  fun z hz γ hγ => ⟨z, hz, by rw [sub_self, map_zero]; exact zero_lt_iff.2 hγ⟩

end Limits

/-! ### The hypothesis on `k(x)^h` -/

section Hypothesis

/-- **The algebraic maximality of `k(x)^h`** (Volume 9, Section 3.55, fact (M1) of the handbook; Volume 5, Corollary 4.5.6 and Theorem 4.5.24). In the setting of Target T1, let the values of `x_1, ..., x_r` be a basis of the value group. Then the henselization `K_B = k(x)^h` in `Ω` is algebraically maximal: each intermediate field of `Ω/K_B` that is algebraic and immediate over `K_B` is `K_B` (`Singularity.IsAlgebraicallyMaximalIn`).

The paper argument. The values of the `x_i` are linearly independent, so the restriction of the valuation to `k(x)` is the monomial valuation with the value group `ℤ ^ r` and the residue field `k` (Section 3.53). This valuation has no transcendence defect: its rational rank `r` is the transcendence degree of `k(x)` over `k`. The trivially valued field `k` is defectless. So the generalized stability theorem of Kuhlmann ([Kuh10, Theorem 1.1], Volume 5, Theorem 4.5.4) shows that `k(x)` is defectless, and so `k(x)^h` is defectless. A henselian defectless field has no proper immediate algebraic extension (Volume 5, Lemma 4.5.5). Theorem 4.5.24 of Volume 5 gives a second proof of the algebraic maximality. The henselization inside `Ω` is isomorphic to `k(x)^h` as a valued field (fact (a) of Section 3.45). -/
def MonomialAlgebraicallyMaximal (p r : ℕ) : Prop :=
  ∀ (k K Ω : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K] [Field Ω]
    [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Algebra k Ω] [IsScalarTower k K Ω]
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K] (W : ValuationSubring Ω),
    IsT1Setting r k K Ω V W → ∀ x : Fin r → K, IsValueBasis V x →
      IsAlgebraicallyMaximalIn
        (henselization W.valuation ((adjoin k (Set.range x)).map (IsScalarTower.toAlgHom k K Ω)))
        W.valuation

end Hypothesis

/-! ### The complete case -/

section Complete

variable {k K Ω : Type*} [Field k] [Field K] [Algebra k K] [Field Ω] [Algebra K Ω] [Algebra k Ω]
  [IsScalarTower k K Ω]

/-- The polynomial `g.map (F → F')` for intermediate fields `F ≤ F'` has the same values as `g`. -/
theorem aeval_map_inclusion {F F' : IntermediateField k Ω} (h : F ≤ F') (g : F[X]) (β : Ω) :
    aeval β (g.map (inclusion h).toRingHom) = aeval β g := by
  rw [aeval_def, aeval_def, eval₂_map]
  rfl

/-- A root of a monic polynomial over `F` is integral over each intermediate field `F' ≥ F`, with a minimal polynomial of degree at most the degree of the polynomial. -/
theorem isIntegral_of_le {F F' : IntermediateField k Ω} (h : F ≤ F') {g : F[X]} (hg : g.Monic)
    {β : Ω} (hβ : aeval β g = 0) :
    IsIntegral F' β ∧ (minpoly F' β).natDegree ≤ g.natDegree := by
  have hm : (g.map (inclusion h).toRingHom).Monic := hg.map _
  have h0 : aeval β (g.map (inclusion h).toRingHom) = 0 := by rw [aeval_map_inclusion, hβ]
  refine ⟨⟨_, hm, by rw [← aeval_def]; exact h0⟩, ?_⟩
  rw [← natDegree_map (inclusion h).toRingHom]
  exact natDegree_le_natDegree (minpoly.min F' β hm h0)

variable {V : ValuationSubring K} {W : ValuationSubring Ω}

/-- **The values and residues of `K^h`.** Let `W ∩ K = V`, let the values of `x_1, ..., x_n` be a basis of the value group of `V`, and let the residue field of `V` be `k`. Let `K` be dense in `K^h`. Then each nonzero `u ∈ K^h` has the value of an element of `k(x)`, and each `u ∈ K^h` of value 1 has the residue of an element of `k(x)`. -/
theorem exists_mem_adjoin_of_mem_henselization [Algebra k V] [IsScalarTower k V K]
    (hVW : W.comap (algebraMap K Ω) = V)
    (hres : Function.Surjective (algebraMap k (ResidueField V))) {n : ℕ} {x : Fin n → K}
    (hx : IsValueBasis V x)
    (hdense : ∀ z y : Ω, z ∈ henselization W.valuation (IsScalarTower.toAlgHom k K Ω).fieldRange →
      y ≠ 0 → ∃ c ∈ (IsScalarTower.toAlgHom k K Ω).fieldRange, W.valuation (z - c) < W.valuation y)
    {u : Ω} (hu : u ∈ henselization W.valuation (IsScalarTower.toAlgHom k K Ω).fieldRange) :
    (u ≠ 0 → ∃ b ∈ (adjoin k (Set.range x)).map (IsScalarTower.toAlgHom k K Ω),
      W.valuation u = W.valuation b) ∧
    (W.valuation u = 1 → ∃ b ∈ (adjoin k (Set.range x)).map (IsScalarTower.toAlgHom k K Ω),
      W.valuation (u - b) < 1) := by
  set ι := IsScalarTower.toAlgHom k K Ω with hι
  constructor
  · intro hu0
    obtain ⟨c', hc', hlt⟩ := hdense u u hu hu0
    obtain ⟨a, rfl⟩ := AlgHom.mem_fieldRange.1 hc'
    have hca : W.valuation (ι a) = W.valuation u := by
      apply Valuation.map_eq_of_sub_lt
      rwa [Valuation.map_sub_swap]
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [map_zero, map_zero] at hca
      exact (Valuation.ne_zero_iff _).2 hu0 hca.symm
    obtain ⟨e, he⟩ := hx.value a ha0
    refine ⟨ι (laurentMonomial x e),
      (IntermediateField.mem_map _).2 ⟨_, laurentMonomial_mem_adjoin x e, rfl⟩, ?_⟩
    rw [← hca]
    exact (valuation_eq_iff_of_comap_eq hVW _ _).1 he
  · intro hu1
    obtain ⟨c', hc', hlt⟩ := hdense u 1 hu one_ne_zero
    rw [map_one] at hlt
    obtain ⟨a, rfl⟩ := AlgHom.mem_fieldRange.1 hc'
    have hca : W.valuation (ι a) = 1 := by
      rw [← hu1]
      apply Valuation.map_eq_of_sub_lt
      rwa [Valuation.map_sub_swap, hu1]
    have ha1 : V.valuation a = 1 :=
      (valuation_eq_one_iff_of_comap_eq hVW a).2 hca
    obtain ⟨c, hc⟩ := exists_valuation_sub_lt_one hres ha1
    refine ⟨ι (algebraMap k K c), (IntermediateField.mem_map _).2 ⟨_, IntermediateField.algebraMap_mem _ c, rfl⟩, ?_⟩
    have hc' : W.valuation (ι a - ι (algebraMap k K c)) < 1 := by
      have := (valuation_lt_iff_of_comap_eq hVW (a - algebraMap k K c) 1).1 (by rwa [map_one])
      rwa [map_one, map_one, map_sub] at this
    have e : u - ι (algebraMap k K c) = (u - ι a) + (ι a - ι (algebraMap k K c)) := by ring
    rw [e]
    exact (Valuation.map_add _ _ _).trans_lt (max_lt hlt hc')

/-- **The complete case** (Volume 9, Proposition 3.55.3, part 2 of the handbook). Let `W ∩ K = V`, with `Ω/K` algebraic and the residue field of `V` equal to `k`. Let the values of `x_1, ..., x_n` be a basis of the value group of `V`, let `t ∈ K` be a limit of elements of `k(x)`, and let `K/E` be separable for `E = k(x, t)`. Let each intermediate field of `Ω/k` be dense in its henselization, and let `k(x)^h` be algebraically maximal. Then `K ⊆ E^h`. -/
theorem le_henselization_of_isAlgebraicallyMaximalIn [IsAlgClosed Ω] [Algebra.IsAlgebraic K Ω] [Algebra k V]
    [IsScalarTower k V K] (hVW : W.comap (algebraMap K Ω) = V)
    (hres : Function.Surjective (algebraMap k (ResidueField V)))
    (hdense : ∀ (F : IntermediateField k Ω) (z y : Ω), z ∈ henselization W.valuation F → y ≠ 0 →
      ∃ c ∈ F, W.valuation (z - c) < W.valuation y)
    {n : ℕ} {x : Fin n → K} (hx : IsValueBasis V x) {t : K}
    (hsep : Algebra.IsSeparable (adjoin k (insert t (Set.range x))) K)
    (hlim : ∀ y : K, y ≠ 0 → ∃ c ∈ adjoin k (Set.range x), V.valuation (t - c) < V.valuation y)
    (hAM : IsAlgebraicallyMaximalIn
      (henselization W.valuation ((adjoin k (Set.range x)).map (IsScalarTower.toAlgHom k K Ω)))
      W.valuation) :
    (IsScalarTower.toAlgHom k K Ω).fieldRange ≤ henselization W.valuation
      ((adjoin k (insert t (Set.range x))).map (IsScalarTower.toAlgHom k K Ω)) := by
  classical
  set ι := IsScalarTower.toAlgHom k K Ω with hι
  set E := adjoin k (insert t (Set.range x)) with hE
  set B₀ := adjoin k (Set.range x) with hB₀
  set B := B₀.map ι with hB
  set N := henselization W.valuation (E.map ι) with hN
  set KB := henselization W.valuation B with hKB
  set H := henselization W.valuation ι.fieldRange with hH
  -- The inclusions `B ⊆ K_B ⊆ N ⊆ H`.
  have hBE : B ≤ E.map ι := IntermediateField.map_mono ι
    (adjoin.mono k _ _ (Set.subset_insert _ _))
  have hEK : E.map ι ≤ ι.fieldRange := by
    intro z hz
    obtain ⟨a, -, rfl⟩ := (IntermediateField.mem_map _).1 hz
    exact AlgHom.mem_fieldRange.2 ⟨a, rfl⟩
  have hEN : E.map ι ≤ N := (isHenselizationIn_henselization W.valuation _).le
  have hBKB : B ≤ KB := (isHenselizationIn_henselization W.valuation _).le
  have hKBN : KB ≤ N := (isHenselizationIn_henselization W.valuation B).mono hBE
    (isHenselizationIn_henselization W.valuation _)
  have hNH : N ≤ H := (isHenselizationIn_henselization W.valuation _).mono hEK
    (isHenselizationIn_henselization W.valuation _)
  have hKH : ι.fieldRange ≤ H := (isHenselizationIn_henselization W.valuation _).le
  have hKBH : KB ≤ H := hKBN.trans hNH
  have : HenselianLocalRing (W.valuation.valuationSubring.comap (algebraMap N Ω)) :=
    (isHenselizationIn_henselization W.valuation (E.map ι)).isHenselianIn
  -- Step 1: `B` is dense in `E`, and so in `N`.
  have hlimE : E ≤ limits V.valuation B₀ := by
    rw [hE, adjoin_le_iff]
    rintro z (rfl | ⟨i, rfl⟩)
    · intro γ hγ
      obtain ⟨y, rfl⟩ := V.valuation_surjective γ
      exact hlim y fun h => hγ (by rw [h, map_zero])
    · exact le_limits _ _ (subset_adjoin k _ ⟨i, rfl⟩)
  have hBN : ∀ z ∈ N, ∀ s : Ω, s ≠ 0 → ∃ b ∈ B, W.valuation (z - b) < W.valuation s := by
    intro z hz s hs
    obtain ⟨e', he', h1⟩ := hdense (E.map ι) z s hz hs
    obtain ⟨a, ha, rfl⟩ := (IntermediateField.mem_map _).1 he'
    obtain ⟨y, hy0, hy⟩ := exists_valuation_algebraMap_le (K := K) W.valuation hs
    obtain ⟨c, hc, h2⟩ := hlimE ha (V.valuation y) ((Valuation.ne_zero_iff _).2 hy0)
    refine ⟨ι c, (IntermediateField.mem_map _).2 ⟨c, hc, rfl⟩, ?_⟩
    have h2' : W.valuation (ι a - ι c) < W.valuation (algebraMap K Ω y) := by
      have := (valuation_lt_iff_of_comap_eq hVW _ _).1 h2
      rwa [map_sub] at this
    have e : z - ι c = (z - ι a) + (ι a - ι c) := by ring
    rw [e]
    exact (Valuation.map_add _ _ _).trans_lt (max_lt h1 (h2'.trans_le hy))
  -- Step 2: the values and the residues of `H` are those of `B`.
  have hHB := fun u (hu : u ∈ H) => exists_mem_adjoin_of_mem_henselization hVW hres hx
    (hdense ι.fieldRange) hu
  -- Step 3: the Krasner argument.
  intro α hαK
  obtain ⟨a, rfl⟩ := AlgHom.mem_fieldRange.1 hαK
  -- The element `α` is separable over `N`.
  have hαsep : IsSeparable N (ι a) := by
    have ha : IsSeparable E a := Algebra.IsSeparable.isSeparable E a
    let φ : E →+* N := ((inclusion hEN).comp (E.equivMap ι).toAlgHom).toRingHom
    refine Polynomial.Separable.of_dvd (Polynomial.Separable.map (p := minpoly E a) ha (f := φ))
      (minpoly.dvd N _ ?_)
    rw [aeval_def, eval₂_map]
    have e : (algebraMap N Ω).comp φ = (algebraMap K Ω).comp (algebraMap E K) := rfl
    have eα : ι a = algebraMap K Ω a := rfl
    rw [e, eα, ← hom_eval₂, ← aeval_def, minpoly.aeval, map_zero]
  set α := ι a with hα
  have hint : IsIntegral N α := hαsep.isIntegral
  set f := minpoly N α with hf
  set d := f.natDegree with hd
  -- A bound for the distances to the other conjugates.
  obtain ⟨y₀, hy₀, hconjle⟩ := exists_ne_zero_valuation_le W.valuation α
    ((f.aroots Ω).toFinset.erase α) (Finset.notMem_erase α _)
  obtain ⟨m, hm0, hm1, hmα⟩ : ∃ m : Ω, m ≠ 0 ∧ 1 ≤ W.valuation m ∧
      W.valuation α ≤ W.valuation m := by
    by_cases h : 1 ≤ W.valuation α
    · refine ⟨α, fun h0 => ?_, h, le_rfl⟩
      rw [h0, map_zero] at h
      exact absurd h (not_le.2 zero_lt_one)
    · exact ⟨1, one_ne_zero, by rw [map_one], by rw [map_one]; exact (not_le.1 h).le⟩
  set s : Ω := y₀ ^ d / m ^ d with hs
  have hs0 : s ≠ 0 := div_ne_zero (pow_ne_zero _ hy₀) (pow_ne_zero _ hm0)
  -- The approximations `b_i ∈ B` of the coefficients of `f`.
  have happ : ∀ i : Fin d, ∃ b ∈ B, W.valuation (algebraMap N Ω (f.coeff i) - b) < W.valuation s :=
    fun i => hBN _ (f.coeff i).2 s hs0
  choose b hbB hb using happ
  let bB : Fin d → B := fun i => ⟨b i, hbB i⟩
  let gB : B[X] := X ^ d + ∑ i : Fin d, C (bB i) * X ^ (i : ℕ)
  have hgBm : gB.Monic := monic_X_pow_add (degree_sum_fin_lt _)
  have hgBd : gB.natDegree = d := by
    rw [natDegree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact degree_sum_fin_lt _),
      natDegree_X_pow]
  -- The root `β` of `g` near `α`.
  have hfm : (f.map (algebraMap N Ω)).Monic := (minpoly.monic hint).map _
  obtain ⟨β, hβ0, hβα⟩ := exists_root_valuation_sub_lt W.valuation hfm (natDegree_map _)
    (by rw [eval_map, ← aeval_def, minpoly.aeval]) ((Valuation.ne_zero_iff _).2 hy₀) b
    (fun i => by
      rw [coeff_map, map_mul, Valuation.map_sub_swap]
      calc W.valuation (algebraMap N Ω (f.coeff i) - b i) * W.valuation (α ^ (i : ℕ))
          ≤ W.valuation (algebraMap N Ω (f.coeff i) - b i) * W.valuation (m ^ d) := by
            gcongr
            rw [map_pow, map_pow]
            exact (pow_le_pow_left' hmα _).trans (pow_le_pow_right' hm1 i.2.le)
        _ < W.valuation s * W.valuation (m ^ d) := by
            have : 0 < W.valuation (m ^ d) :=
              zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (pow_ne_zero _ hm0))
            gcongr
            exact hb i
        _ = W.valuation y₀ ^ d := by
            rw [← map_mul, hs, div_mul_cancel₀ _ (pow_ne_zero _ hm0), map_pow])
  have hβB : aeval β gB = 0 := by
    rw [← hβ0]
    simp [gB, bB, aeval_def, eval₂_finsetSum, eval_finsetSum]
    rfl
  -- Krasner's lemma: `α ∈ N(β)`.
  obtain ⟨hβN, hβNd⟩ := isIntegral_of_le (hBKB.trans hKBN) hgBm hβB
  have hαβ : α ∈ N⟮β⟯ := by
    refine mem_adjoin_of_valuation_sub_lt W.valuation hαsep hβN.isAlgebraic fun α' h1 h2 => ?_
    have hmem : α' ∈ (f.aroots Ω).toFinset.erase α :=
      Finset.mem_erase.2 ⟨Ne.symm h2, Multiset.mem_toFinset.2
        ((isConjRoot_iff_mem_minpoly_aroots hint).1 h1)⟩
    exact hβα.trans_le (hconjle α' hmem)
  -- The degrees: `N(β) = N(α)`, so `β ∈ H`.
  have hβH : β ∈ H := by
    have : FiniteDimensional N N⟮β⟯ := adjoin.finiteDimensional hβN
    have heq : N⟮α⟯ = N⟮β⟯ := IntermediateField.eq_of_le_of_finrank_le
      (adjoin_simple_le_iff.2 hαβ) (by
        rw [adjoin.finrank hβN, adjoin.finrank hint]
        exact hβNd.trans hgBd.le)
    have hle : N⟮α⟯ ≤ IntermediateField.extendScalars hNH := adjoin_simple_le_iff.2 (hKH hαK)
    exact hle (heq ▸ mem_adjoin_simple_self N β)
  -- Step 4: the algebraic maximality gives `β ∈ K_B`.
  have hβKB : β ∈ KB := by
    obtain ⟨hβKBi, -⟩ := isIntegral_of_le hBKB hgBm hβB
    have : FiniteDimensional KB KB⟮β⟯ := adjoin.finiteDimensional hβKBi
    have hsub : ∀ u ∈ KB⟮β⟯, u ∈ H := fun u hu =>
      (adjoin_simple_le_iff.2 hβH : KB⟮β⟯ ≤ IntermediateField.extendScalars hKBH) hu
    have hbot := hAM KB⟮β⟯ inferInstance ⟨fun u hu hu0 => ?_, fun u hu hu1 => ?_⟩
    · have hmem := mem_adjoin_simple_self KB β
      rw [hbot] at hmem
      obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 hmem
      rw [← hc]
      exact c.2
    · obtain ⟨b', hb', hv⟩ := (hHB u (hsub u hu)).1 hu0
      exact ⟨⟨b', hBKB hb'⟩, hv⟩
    · obtain ⟨b', hb', hv⟩ := (hHB u (hsub u hu)).2 hu1
      exact ⟨⟨b', hBKB hb'⟩, hv⟩
  -- So `N(β) = N` and `α ∈ N`.
  have hbot : N⟮β⟯ = ⊥ :=
    adjoin_simple_eq_bot_iff.2 (IntermediateField.mem_bot.2 ⟨⟨β, hKBN hβKB⟩, rfl⟩)
  rw [hbot] at hαβ
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 hαβ
  rw [← hc]
  exact c.2

end Complete

/-- **The complete case from two smaller hypotheses** (Volume 9, Proposition 3.55.3, part 2 of the handbook). The density of each intermediate field of `Ω/k` in its henselization (`HenselizationDense`, Lemma 4.5.1 and fact (M2)) and the algebraic maximality of `k(x)^h` (`MonomialAlgebraicallyMaximal`, fact (M1)) give `CompleteCase p r`. -/
theorem completeCase_of_algebraicallyMaximal {p r : ℕ} (hD : HenselizationDense.{u} p r)
    (hM : MonomialAlgebraicallyMaximal.{u} p r) : CompleteCase.{u} p r := by
  intro k K Ω _ _ _ _ _ _ _ _ _ _ _ V _ _ W hS x t hx _ hsep hlim
  exact le_henselization_of_isAlgebraicallyMaximalIn hS.comap_eq hS.data.residue_surjective
    (hD k K Ω V W hS) hx hsep hlim (hM k K Ω V W hS x hx)

end T1CompleteCase

end Singularity
