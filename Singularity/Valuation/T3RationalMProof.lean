/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3RFKeyChain
import Singularity.Valuation.ValueCosets

/-!
# The named hypothesis `RationalM` of Target T3 (box R1)

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box R1 of the critical path to A4. It proves the named hypothesis `Singularity.T3Assembly.RationalM p r` of `Singularity.T3Assembly.T3Hypotheses`. This is Theorem 7.5.30 of Volume 9 of the handbook (Theorem 3.47.2, part 3, in case (a)) in the form that the step from part 3 to part 1 of Theorem 7.5.36 (Proposition 3.50.7) uses. The proof uses one named hypothesis, `LimitStepFactsRF r`. It states the quoted input `Singularity.T3CaseAInfinite.LimitStepFacts` ([Nar21, Proposition 3.5], [NN, Section 7] and [Kuh10, Theorem 1.1], see Lemma 7.5.21 and Theorem 7.5.11) for the valuations of Setting RF (Definition 7.5.9).

## Main definitions

* `LimitStepFactsRF r`: for each algebraically closed field `k`, each field `K` over `k`, each valuation ring `V` of `K` of rank one with the residue field `k`, each `x_1, ..., x_r ∈ K` with nonzero free values and each `w ∈ K` such that `w, x_1, ..., x_r` are algebraically independent over `k`, the valuation `f ↦ v(f(w))` of `k(x)[X]` (`Singularity.T3RFKeyChain.rfValuation`) satisfies `LimitStepFacts`. These are the valuations of Setting RF.

## Main results

* `mem_valueGroup_of_mem_adjoin`: the value of a nonzero element of `E = k(x, w)` is in the value group of `ν = rfValuation k V x w`. Each element of `E` is a quotient of two polynomials in `w` over `k(x)`.
* `pow_mem_valueGroup`: if `K/E` is finite of degree `n`, then `γ ^ n!` is in the value group of `ν` for each value `γ` of `K`. This is the bound `e ≤ [K : E]` on the ramification index (`Singularity.le_finrank_of_valuation_pow`).
* `not_fg_valueGroup`: if `K/E` is finite and the value group of `V` is not finitely generated, then the value group of `ν` is not finitely generated.
* `algebraicIndependent_of_finiteDimensional`: if `trdeg_k K = r + 1` and `K/E` is finite, then `t, x_1, ..., x_r` are algebraically independent over `k`.
* `rationalM_of_limitStepFactsRF`: Theorem 7.5.30 in case (a), the named hypothesis `RationalM p r`, from `LimitStepFactsRF r`.

## The proof

Let `E = k(x, t)` with `K/E` finite, as in `RationalM`. The data `IsT2Data` give the rank one and the residue field `k`. The transcendence degree of `K` is `r + 1` and `K` is algebraic over `E`, so the `r + 1` generators `t, x_1, ..., x_r` of `E` form a transcendence basis. So `E` is in Setting RF with `K_0 = k(x)` and `ν = rfValuation k V x t` (Corollary 7.5.23). The value group of `ν` is the value group of `E`. Let `n = [K : E]`. For each nonzero `y ∈ K`, the values `v(y) ^ i` for `0 ≤ i ≤ n` are not all in different cosets of the value group of `E`, because elements with values in different cosets are linearly independent over `E`. So `v(y) ^ i` is the value of an element of `E` for some `0 < i ≤ n`, and `v(y) ^ n!` is in the value group of `E`. The value group of `K` is torsion free, so `γ ↦ γ ^ n!` embeds it in the value group of `E`. If the value group of `E` were finitely generated, then so would be the value group of `K`, because `ℤ` is noetherian. So the value group of `ν` is not finitely generated, and `Singularity.T3RFKeyChain.hasPropertyM_of_not_fg` (box B2) gives the property M of `E`.

## The scope of the result

* The named hypothesis `LimitStepFactsRF` is the quoted input of Lemma 7.5.21: [Nar21, Proposition 3.5], Theorem 7.5.13 ([NN, Section 7]) and the theorem of Kuhlmann [Kuh10, Theorem 1.1] (Theorem 7.5.11). It is not proved here. It does not mention the property M. `Singularity.T3LimitStepRF.limitStepFactsRF_of_defectless` proves it by Lemma 7.5.45, with a defectless henselization (Corollary 5.12.4, part 1) as the only named hypothesis. `Singularity.T3RankOneDefectless.limitStepFactsRF_holds` proves it with no named hypothesis (#1013).
* The proof does not use the premise `p.Prime` of `RationalM`, and it does not use the characteristic of `k`.
* `#print axioms rationalM_of_limitStepFactsRF` shows only `propext`, `Classical.choice` and `Quot.sound`.

## References

* The handbook, Volume 9, Section 7.5 (Definition 7.5.9, Theorems 7.5.11 and 7.5.13, Lemma 7.5.21, Corollary 7.5.23, Theorem 7.5.30 and Theorem 7.5.36) and Sections 3.46, 3.47 and 3.50 (Theorem 3.47.2 and Proposition 3.50.7).
* [NN] E. Nart and J. Novacoski, the theorem on limit key polynomials quoted in Theorem 7.5.13 of Volume 9.
* [Kuh10] F.-V. Kuhlmann, Elimination of ramification I: the generalized stability theorem, Trans. Amer. Math. Soc. 362 (2010).
* [Nar21] E. Nart, MacLane-Vaquié chains of valuations on a polynomial ring, arXiv 1911.01714.
-/

open Polynomial IntermediateField Module

namespace Singularity

namespace T3RationalMProof

open T1DescentAssembly T2Assembly T3Assembly T3AdmissibleSequence T3RFKeyChain

universe u

/-! ### The named hypothesis -/

/-- **The quoted input of Lemma 7.5.21 in Setting RF** (Volume 9, Lemma 7.5.21 and Theorems 7.5.11 and 7.5.13 of the handbook, with Definition 7.5.9). Let `k` be algebraically closed, let `V` be a valuation ring of `K` over `k` of rank one with the residue field `k`, let `x_1, ..., x_r ∈ K` be nonzero with values that are linearly independent over `ℤ`, and let `w, x_1, ..., x_r` be algebraically independent over `k`. Then the valuation `f ↦ v(f(w))` of `k(x)[X]` satisfies `Singularity.T3CaseAInfinite.LimitStepFacts`. These are the results [Nar21, Proposition 3.5], [NN, Section 7] and [Kuh10, Theorem 1.1] for the valuations of Setting RF. Status: quoted from the literature in the handbook. It is proved in Lean as `Singularity.T3RankOneDefectless.limitStepFactsRF_holds` (#1013), by Lemma 7.5.45. -/
def LimitStepFactsRF (r : ℕ) : Prop :=
  ∀ (k K : Type u) [Field k] [IsAlgClosed k] [Field K] [Algebra k K] (V : ValuationSubring K)
    [Algebra k V] [IsScalarTower k V K], ringKrullDim V = 1 →
    Function.Surjective (algebraMap k (IsLocalRing.ResidueField V)) →
    ∀ (x : Fin r → K) (w : K), (∀ i, x i ≠ 0) → HasFreeValues V x →
      AlgebraicIndependent k (fun o : Option (Fin r) => o.elim w x) →
        T3CaseAInfinite.LimitStepFacts (rfValuation k V x w)

/-! ### The value group of `k(x, w)` -/

section ValueGroup

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {V : ValuationSubring K} {r : ℕ}
  {x : Fin r → K} {w : K}

/-- **The values of `E = k(x, w)`.** The value of a nonzero element `c` of `E` is in the value group of `ν = rfValuation k V x w`. The element `c` is a quotient `f(w) / g(w)` of two polynomials over `k(x)`. -/
theorem mem_valueGroup_of_mem_adjoin {c : K} (hc : c ∈ adjoin k (insert w (Set.range x)))
    {u : V.ValueGroupˣ} (hu : (u : V.ValueGroup) = V.valuation c) :
    u ∈ valueGroup (rfValuation k V x w) := by
  rw [← Set.union_singleton, ← adjoin_adjoin_left, mem_restrictScalars] at hc
  obtain ⟨f, g, rfl⟩ := (mem_adjoin_simple_iff _ c).1 hc
  have hc0 : V.valuation (aeval w f / aeval w g) ≠ 0 := hu ▸ u.ne_zero
  have hg : aeval w g ≠ 0 := fun h => hc0 (by rw [h, div_zero, map_zero])
  have hf : aeval w f ≠ 0 := fun h => hc0 (by rw [h, zero_div, map_zero])
  set uf := Units.mk0 (V.valuation (aeval w f)) ((Valuation.ne_zero_iff _).2 hf)
  set ug := Units.mk0 (V.valuation (aeval w g)) ((Valuation.ne_zero_iff _).2 hg)
  have huf : uf ∈ valueGroup (rfValuation k V x w) := Subgroup.subset_closure ⟨f, rfl⟩
  have hug : ug ∈ valueGroup (rfValuation k V x w) := Subgroup.subset_closure ⟨g, rfl⟩
  have heq : u = uf * ug⁻¹ := by
    apply Units.ext
    rw [hu, map_div₀, Units.val_mul, Units.val_inv_eq_inv_val, div_eq_mul_inv]
    rfl
  rw [heq]
  exact Subgroup.mul_mem _ huf (Subgroup.inv_mem _ hug)

variable [FiniteDimensional (adjoin k (insert w (Set.range x))) K]

/-- **The bound on the ramification index** (`e ≤ [K : E]`). Let `K` be finite of degree `n` over `E = k(x, w)`. Then for each unit `u` of the value group of `V`, the power `u ^ n!` is in the value group of `ν = rfValuation k V x w`. Some power `u ^ i` with `0 < i ≤ n` is a value of `E` (`Singularity.le_finrank_of_valuation_pow`), and `i` divides `n!`. -/
theorem pow_mem_valueGroup (u : V.ValueGroupˣ) :
    u ^ (finrank (adjoin k (insert w (Set.range x))) K).factorial ∈
      valueGroup (rfValuation k V x w) := by
  set d := finrank (adjoin k (insert w (Set.range x))) K
  obtain ⟨y, hy⟩ := V.valuation_surjective (u : V.ValueGroup)
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [map_zero] at hy
    exact u.ne_zero hy.symm
  have hex : ∃ i : ℕ, 0 < i ∧ i < d + 1 ∧ ∃ c : adjoin k (insert w (Set.range x)),
      V.valuation y ^ i = V.valuation (algebraMap _ K c) := by
    by_contra h
    push Not at h
    have := le_finrank_of_valuation_pow (v := V.valuation) hy0 (n := d + 1) h
    omega
  obtain ⟨i, hi0, hid, c, hc⟩ := hex
  have hui : u ^ i ∈ valueGroup (rfValuation k V x w) :=
    mem_valueGroup_of_mem_adjoin c.2 (by rw [Units.val_pow_eq_pow_val, ← hy, hc]; rfl)
  obtain ⟨m, hm⟩ := Nat.dvd_factorial hi0 (by omega : i ≤ d)
  rw [hm, pow_mul]
  exact Subgroup.pow_mem _ hui m

/-- **The value group of `E` is not finitely generated** (Volume 9, Theorem 7.5.36 of the handbook, the step from part 3 to part 1). Let `K` be finite over `E = k(x, w)`, and let the value group of `V` not be finitely generated. Then the value group of `ν = rfValuation k V x w` is not finitely generated. The map `γ ↦ γ ^ n!` embeds the value group of `V` in the value group of `ν`, and a subgroup of a finitely generated abelian group is finitely generated. -/
theorem not_fg_valueGroup (hfin : ¬ Module.Finite ℤ (Additive V.ValueGroupˣ)) :
    ¬ (valueGroup (rfValuation k V x w)).FG := by
  intro hH
  apply hfin
  set H := valueGroup (rfValuation k V x w)
  set N := (finrank (adjoin k (insert w (Set.range x))) K).factorial
  have hN : N ≠ 0 := Nat.factorial_ne_zero _
  let φ : V.ValueGroupˣ →* H :=
    { toFun := fun u => ⟨u ^ N, pow_mem_valueGroup u⟩
      map_one' := by
        ext
        simp
      map_mul' := fun a b => by
        ext
        simp [mul_pow] }
  have hφ : Function.Injective φ := fun a b h =>
    (pow_left_strictMono hN).injective (congrArg Subtype.val h)
  have : Group.FG H := (Group.fg_iff_subgroup_fg H).2 hH
  have : Module.Finite ℤ (Additive H) :=
    Module.Finite.iff_addGroup_fg.2 ((AddGroup.fg_iff_mul_fg (H := Additive H)).2 this)
  exact Module.Finite.of_injective (MonoidHom.toAdditive φ).toIntLinearMap hφ

end ValueGroup

/-! ### Setting RF -/

section Independence

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {r : ℕ} {x : Fin r → K} {t : K}

/-- **The generators of `E` are algebraically independent** (Volume 9, Theorem 7.5.30 of the handbook, the remark on the transcendence degree). If `trdeg_k K = r + 1` and `K` is finite over `E = k(x, t)`, then `t, x_1, ..., x_r` are algebraically independent over `k`. -/
theorem algebraicIndependent_of_finiteDimensional (htr : Algebra.trdeg k K = (r + 1 : ℕ))
    [FiniteDimensional (adjoin k (insert t (Set.range x))) K] :
    AlgebraicIndependent k (fun o : Option (Fin r) => o.elim t x) := by
  set ζ : Option (Fin r) → K := fun o => o.elim t x
  have hrange : Set.range ζ = insert t (Set.range x) := by
    ext y
    simp [ζ, Option.exists, eq_comm]
  have : Algebra.IsAlgebraic (adjoin k (Set.range ζ)) K := by
    rw [hrange]
    infer_instance
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range ζ)) K :=
    isAlgebraic_adjoin_iff_top.mp this
  refine (Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite k ζ ?_).1
  rw [htr]
  simp

end Independence

/-! ### The main theorem -/

/-- **Theorem 7.5.30 in case (a)** (Volume 9, Theorem 3.47.2, part 3, in case (a), of the handbook, in the form of the step from part 3 to part 1 of Theorem 7.5.36). The named hypothesis `Singularity.T3Assembly.RationalM p r` holds if the quoted input `LimitStepFactsRF r` holds. Let `K` be finite over `E = k(x, t)` in the setting of `RationalM`. Then `t, x_1, ..., x_r` are algebraically independent (`algebraicIndependent_of_finiteDimensional`), and the value group of `E` is not finitely generated (`not_fg_valueGroup`). So `Singularity.T3RFKeyChain.hasPropertyM_of_not_fg` gives the property M of `E`. -/
theorem rationalM_of_limitStepFactsRF {p r : ℕ} (h : LimitStepFactsRF.{u} r) :
    RationalM.{u} p r := by
  intro _ k K _ _ _ _ _ V _ _ hD hfin x t hx0 hfree hfd
  have hind := algebraicIndependent_of_finiteDimensional (x := x) (t := t) hD.trdeg
  let g : Fin r → Additive V.ValueGroupˣ := fun i =>
    Additive.ofMul (Units.mk0 (V.valuation (x i)) ((Valuation.ne_zero_iff _).2 (hx0 i)))
  exact (hasPropertyM_of_not_fg (g := g) hD.ringKrullDim_eq hD.residue_surjective (fun _ => rfl)
    hfree hind (h k K V hD.ringKrullDim_eq hD.residue_surjective x t hx0 hfree hind)
    (not_fg_valueGroup hfin)).1

end T3RationalMProof

end Singularity
