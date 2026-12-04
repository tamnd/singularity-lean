/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3ClosurePDegree
import Singularity.Valuation.T1CompleteCase

/-!
# The finiteness of the analytic bound when `d = m + 1`

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box B3 of the proof tree, on the completion and its `p`-degree. It proves the claim of Theorem 7.2.15 of Volume 9 of the handbook (Theorem 6.8.12) that each `Λ_i` is finite when `d = m + 1`, and the fact (F6) of Section 7.2 that this claim uses.

The fields are subfields of one algebraically closed complete valued field `Ω` of characteristic `p` with values in `ℝ≥0`, as in `T3ClosurePDegree`. Let `F` be a subfield with a valuation that is not trivial, let `k ≤ F` be perfect, and let `ζ = (ζ_0, ..., ζ_m)` be a family in the closure `F̂` of `F` such that `F` is algebraic over `k(ζ)`. For example, `ζ` is a transcendence basis of `F^h` over `k`, since `F^h ⊆ F̂`. For each `i`, let `K_i = k(ζ_j : j ≠ i)` and let `K̃_i` be its algebraic closure in `Ω`. In additive notation the handbook puts `Λ_i = sup_{a ∈ K̃_i} ν(ζ_i - a)`. In the multiplicative notation of the repository, `Λ_i` is finite if and only if there is `ε > 0` with `ε ≤ v (ζ_i - a)` for each `a ∈ K̃_i`.

## Main results

* `Singularity.T3AnalyticBound.mem_closure_iff_valuation`: `x` is in the closure of `s` if and only if for each `ε > 0` some `b ∈ s` has `v (x - b) < ε`.
* `Singularity.T3AnalyticBound.mem_closure_of_eval_eq_zero`: the fact (F6), in the form of roots. Let `B` be a subfield of `Ω` that contains each element of `Ω` that is integral over `B`. If a monic polynomial has its coefficients in the closure of `B`, then its roots are in the closure of `B`.
* `Singularity.T3AnalyticBound.mem_closure_algClosure_of_isIntegral` and `Singularity.T3AnalyticBound.algClosure_le_topologicalClosure`: the fact (F6). The closure `C` of the algebraic closure of a subfield in `Ω` is algebraically closed in `Ω`. So if `K ≤ C`, then `K̃ ≤ C`.
* `Singularity.T3AnalyticBound.exists_pos_le_valuation_sub`: Theorem 7.2.15, the claim that each `Λ_i` is finite. If `[F̂ : F̂^p] = p ^ (m + 1)`, then for each `i` there is `ε > 0` with `ε ≤ v (ζ_i - a)` for each `a ∈ K̃_i`.

## The proof

For (F6), let `x` be a root of a monic polynomial `f` of degree `n` with coefficients in the closure of `B`, and let `ρ > 0`. Take `b_j ∈ B` near the coefficients `f_j`, with `v ((b_j - f_j) x ^ j) < ρ ^ n`. By the continuity of roots (Lemma 3.55.1, `T1CompleteCase.exists_root_valuation_sub_lt`), the polynomial `X ^ n + Σ b_j X ^ j` has a root `β` with `v (x - β) < ρ`. The element `β` is integral over `B`, so `β ∈ B`. So `x` is in the closure of `B`. The algebraic closure `K̃` of `K` in `Ω` contains each element of `Ω` that is integral over `K̃` (`algebraicClosure.algebraicClosure_eq_bot`). So the closure `C` of `K̃` contains each element of `Ω` that is integral over `C`.

For Theorem 7.2.15, assume that `ζ_i` is in the closure `C` of `K̃_i`. Then `C` contains `k`, each `ζ_j` with `j ≠ i`, and `ζ_i`, so it contains `k(ζ)`. By (F6) it contains the algebraic closure of `k(ζ)`, so it contains `F`. The field `C` is closed, so it contains `F̂`. Theorem 7.2.12 (`T3ClosurePDegree.finiteDimensional_and_pDegree_closure_le`), for the henselian field `F̂` and the `m` elements `ζ_j` with `j ≠ i`, gives `[F̂ : F̂^p] ≤ p ^ m`. This contradicts `[F̂ : F̂^p] = p ^ (m + 1)`. So `ζ_i` is not in `C`, and this is the claim.

## The scope

* The claim that `Λ = (Λ_0, ..., Λ_m)` is a bound in the sense of Section 3.52, and the claim that `(ζ, ν)` is analytically bounded exactly when `d = m + 1`, are not proved. They need Lemma 3.52.10, Proposition 7.2.14 and the definitions of Section 3.52, which are not in the library.
* The family `ζ` lies in `F̂` and `F` is algebraic over `k(ζ)`. The handbook takes `ζ` in `F^h`, which lies in `F̂` (fact (F2)). This file does not use the henselization.
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it, and it does not prove a part of a proof of it.

## References

* The handbook, Volume 9, Section 7.2: the fact (F6), Theorem 7.2.12 and Theorem 7.2.15.
* The handbook, Volume 9, Section 6.8: Theorem 6.8.12.
* The handbook, Volume 9, Section 3.55: Lemma 3.55.1 (the continuity of roots).
-/

open scoped NNReal Polynomial

open Polynomial Singularity.T3CompletionDegree Singularity.T3AxSenTate Singularity.T3ClosurePDegree

namespace Singularity

namespace T3AnalyticBound

section Closure

variable {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0] [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial]

/-- **The closure in terms of the valuation.** An element `x` of `Ω` is in the closure of a set `s` if and only if for each `ε > 0` some `b ∈ s` has `v (x - b) < ε`. -/
theorem mem_closure_iff_valuation {s : Set Ω} {x : Ω} :
    x ∈ closure s ↔ ∀ ε : ℝ≥0, 0 < ε → ∃ b ∈ s, Valued.v (x - b) < ε := by
  let _ := rankOne (Valued.v : Valuation Ω ℝ≥0)
  let _ : NormedField Ω := Valued.toNormedField Ω ℝ≥0
  rw [Metric.mem_closure_iff]
  constructor
  · intro h ε hε
    obtain ⟨b, hb, hd⟩ := h ε (NNReal.coe_pos.mpr hε)
    refine ⟨b, hb, ?_⟩
    rw [dist_eq_norm, norm_eq] at hd
    exact NNReal.coe_lt_coe.mp hd
  · intro h ε hε
    obtain ⟨b, hb, hd⟩ := h ⟨ε, hε.le⟩ (NNReal.coe_pos.mp hε)
    refine ⟨b, hb, ?_⟩
    rw [dist_eq_norm, norm_eq]
    exact NNReal.coe_lt_coe.mpr hd

variable [IsAlgClosed Ω]

/-- **The roots of a polynomial over the closure.** Volume 9, Section 7.2, fact (F6), of the handbook, in the form of roots. Let `B` be a subfield of `Ω` that contains each element of `Ω` that is integral over `B`. Let `f` be a monic polynomial over `Ω` whose coefficients lie in the closure of `B`. Then each root of `f` in `Ω` lies in the closure of `B`. The proof uses the continuity of roots (Lemma 3.55.1). -/
theorem mem_closure_of_eval_eq_zero {B : Subfield Ω} (hB : ∀ x : Ω, IsIntegral B x → x ∈ B)
    {f : Polynomial Ω} (hf : f.Monic) (hfB : ∀ j, f.coeff j ∈ closure (B : Set Ω)) {x : Ω}
    (hx : f.eval x = 0) : x ∈ closure (B : Set Ω) := by
  classical
  rw [mem_closure_iff_valuation]
  intro ρ hρ
  have hρn : 0 < ρ ^ f.natDegree := pow_pos hρ _
  have hex : ∀ j : Fin f.natDegree, ∃ b ∈ B,
      Valued.v ((b - f.coeff j) * x ^ (j : ℕ)) < ρ ^ f.natDegree := by
    intro j
    have hc : 0 < Valued.v x ^ (j : ℕ) + 1 := add_pos_of_nonneg_of_pos zero_le one_pos
    obtain ⟨b, hb, hbv⟩ := mem_closure_iff_valuation.mp (hfB j)
      (ρ ^ f.natDegree / (Valued.v x ^ (j : ℕ) + 1)) (div_pos hρn hc)
    refine ⟨b, hb, ?_⟩
    rw [map_mul, Valuation.map_sub_swap, map_pow]
    calc Valued.v (f.coeff j - b) * Valued.v x ^ (j : ℕ)
        ≤ ρ ^ f.natDegree / (Valued.v x ^ (j : ℕ) + 1) * Valued.v x ^ (j : ℕ) :=
          mul_le_mul_of_nonneg_right hbv.le zero_le
      _ < ρ ^ f.natDegree / (Valued.v x ^ (j : ℕ) + 1) * (Valued.v x ^ (j : ℕ) + 1) :=
          mul_lt_mul_of_pos_left (lt_add_one _) (div_pos hρn hc)
      _ = ρ ^ f.natDegree := div_mul_cancel₀ _ hc.ne'
  choose b hbB hb using hex
  obtain ⟨β, hβ, hxβ⟩ := T1CompleteCase.exists_root_valuation_sub_lt
    (Valued.v : Valuation Ω ℝ≥0) hf rfl hx hρ.ne' b hb
  refine ⟨β, hB β ⟨X ^ f.natDegree + ∑ j : Fin f.natDegree,
    C (⟨b j, hbB j⟩ : B) * X ^ (j : ℕ), monic_X_pow_add (degree_sum_fin_lt _), ?_⟩, hxβ⟩
  rw [eval₂_eq_eval_map]
  convert hβ using 2
  simp only [Polynomial.map_add, Polynomial.map_pow, map_X, Polynomial.map_sum,
    Polynomial.map_mul, map_C]
  rfl

/-- **The algebraic closure is algebraically closed in `Ω`.** Let `K` be a subfield of `Ω`. Each element of `Ω` that is integral over the algebraic closure `K̃` of `K` in `Ω` lies in `K̃`. -/
omit [Valued Ω ℝ≥0] [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial] [IsAlgClosed Ω] in
theorem mem_algClosure_of_isIntegral {K : Subfield Ω} {x : Ω}
    (hx : IsIntegral (algClosure K) x) : x ∈ algClosure K := by
  have hmem : x ∈ algebraicClosure (algebraicClosure K Ω) Ω := mem_algebraicClosure_iff'.2 hx
  rw [algebraicClosure.algebraicClosure_eq_bot, IntermediateField.mem_bot] at hmem
  obtain ⟨y, rfl⟩ := hmem
  exact y.2

/-- **The closure of the algebraic closure is algebraically closed in `Ω`.** Volume 9, Section 7.2, fact (F6), of the handbook. Let `K` be a subfield of `Ω`, and let `C` be the closure of the algebraic closure `K̃` of `K` in `Ω`. Then each element of `Ω` that is integral over `C` lies in `C`. -/
theorem mem_closure_algClosure_of_isIntegral {K : Subfield Ω} {x : Ω}
    (hx : IsIntegral (algClosure K).topologicalClosure x) :
    x ∈ closure (algClosure K : Set Ω) := by
  set C := (algClosure K).topologicalClosure
  refine mem_closure_of_eval_eq_zero (fun y hy => mem_algClosure_of_isIntegral hy)
    ((minpoly.monic hx).map (algebraMap C Ω)) (fun j => ?_) ?_
  · rw [coeff_map]
    exact ((minpoly C x).coeff j).2
  · rw [← eval₂_eq_eval_map]
    exact minpoly.aeval C x

/-- **The algebraic closure lies in the closed field `C`.** Volume 9, Section 7.2, fact (F6), of the handbook. Let `K` and `L` be subfields of `Ω`, and let `C` be the closure of the algebraic closure of `L` in `Ω`. If `K ≤ C`, then the algebraic closure of `K` in `Ω` lies in `C`. -/
theorem algClosure_le_topologicalClosure {K L : Subfield Ω}
    (hK : K ≤ (algClosure L).topologicalClosure) :
    algClosure K ≤ (algClosure L).topologicalClosure := fun _ hx =>
  mem_closure_algClosure_of_isIntegral (isIntegral_of_le hK hx)

end Closure

section Bound

variable {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0] [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial]
  [IsAlgClosed Ω] [CompleteSpace Ω] {p : ℕ} [hp : Fact p.Prime] [CharP Ω p]

/-- **Each `Λ_i` is finite.** Volume 9, Theorem 7.2.15 of the handbook (Theorem 6.8.12), the claim that each `Λ_i` is finite when `d = m + 1`. Let `Ω` be an algebraically closed complete valued field of characteristic `p` with values in `ℝ≥0` and a valuation that is not trivial. Let `k` be a perfect subfield of `Ω`, let `F` be a subfield with `k ≤ F` and a valuation that is not trivial, and let `ζ = (ζ_0, ..., ζ_m)` be a family in the closure `F̂` of `F` such that `F` is algebraic over `k(ζ)`. Assume `[F̂ : F̂^p] = p ^ (m + 1)`. Then for each `i` there is `ε > 0` with `ε ≤ v (ζ_i - a)` for each `a` in the algebraic closure `K̃_i` of `K_i = k(ζ_j : j ≠ i)` in `Ω`. In additive notation, `Λ_i = sup_{a ∈ K̃_i} ν(ζ_i - a)` is finite. -/
theorem exists_pos_le_valuation_sub {k F : Subfield Ω} (hk : ∀ x ∈ k, ∃ y ∈ k, y ^ p = x)
    {m : ℕ} (ζ : Fin (m + 1) → Ω) (hkF : k ≤ F) (hζF : ∀ j, ζ j ∈ F.topologicalClosure)
    (hFζ : F ≤ algClosure (genField k ζ)) (hFv : ∃ x ∈ F, Valued.v x ≠ 0 ∧ Valued.v x ≠ 1)
    (hd : pDegree F.topologicalClosure p = p ^ (m + 1)) (i : Fin (m + 1)) :
    ∃ ε : ℝ≥0, 0 < ε ∧
      ∀ a ∈ algClosure (genField k fun j : Fin m => ζ (i.succAbove j)), ε ≤ Valued.v (ζ i - a) := by
  set z : Fin m → Ω := fun j => ζ (i.succAbove j) with hz
  set C := (algClosure (genField k z)).topologicalClosure with hC
  by_contra hne
  push Not at hne
  -- `ζ i` is in the closure `C` of `K̃_i`.
  have hζi : ζ i ∈ C := by
    show ζ i ∈ closure (algClosure (genField k z) : Set Ω)
    rw [mem_closure_iff_valuation]
    exact fun ε hε => hne ε hε
  have hgen : genField k z ≤ C := fun x hx =>
    Subfield.le_topologicalClosure _
      (mem_algebraicClosure_iff'.2 (isIntegral_algebraMap (x := (⟨x, hx⟩ : genField k z))))
  have hkC : k ≤ C := fun x hx => hgen (Subfield.subset_closure (Or.inl hx))
  have hζC : ∀ j, ζ j ∈ C := by
    intro j
    rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨l, rfl⟩
    · exact hζi
    · exact hgen (Subfield.subset_closure (Or.inr ⟨l, rfl⟩))
  have hEC : genField k ζ ≤ C := by
    refine Subfield.closure_le.mpr ?_
    rintro x (hx | ⟨j, rfl⟩)
    · exact hkC hx
    · exact hζC j
  have hFC : F ≤ C := hFζ.trans (algClosure_le_topologicalClosure hEC)
  set H := F.topologicalClosure with hH
  have hHc : IsClosed (H : Set Ω) := Subfield.isClosed_topologicalClosure F
  have hFH : F ≤ H := Subfield.le_topologicalClosure F
  have hHv : ∃ x ∈ H, Valued.v x ≠ 0 ∧ Valued.v x ≠ 1 :=
    let ⟨x, hx, h⟩ := hFv
    ⟨x, hFH hx, h⟩
  have hHC : (H : Set Ω) ⊆ closure (algClosure (genField k z) : Set Ω) := by
    rw [hH, coe_topologicalClosure]
    exact closure_minimal hFC isClosed_closure
  have hHH : H.topologicalClosure = H :=
    le_antisymm (Subfield.topologicalClosure_minimal H le_rfl hHc)
      (Subfield.le_topologicalClosure H)
  have h := finiteDimensional_and_pDegree_closure_le (p := p) hk z (hkF.trans hFH)
    (fun j => hζF _) (isHenselianIn_of_isClosed hHc hHv) hHv hHC
  rw [hHH, hd] at h
  exact absurd h.2 (not_le.mpr (Nat.pow_lt_pow_right hp.out.one_lt (Nat.lt_succ_self m)))

end Bound

end T3AnalyticBound

end Singularity
