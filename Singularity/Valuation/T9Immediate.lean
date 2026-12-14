/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T9TaylorBound
import Singularity.Valuation.T1AlgebraicMaximal

/-!
# A step of transcendental type is immediate

This file is part of the Lean work on Target T9 (milestone S13, issue #677). It is box F1 of the proof tree of #677. It proves that `E(t)|E` is immediate when `t` is a limit of a pseudo Cauchy sequence in `E` of transcendental type (Volume 9, Lemma 3.58.4, part 3 of the handbook). This is one of the claims of Theorem 3.58.7 besides the property M.

Let `E ⊆ F` be fields (`[Algebra E F]`), let `W` be a valuation subring of `F`, and let `t ∈ F` be a limit of a pseudo Cauchy sequence `c` in `E` of transcendental type. The hypotheses are the hypotheses of Target T9 on `c` and `t` (`IsPseudoCauchySeq`, `IsPseudoLimit` and `IsTranscendentalType`). The file does not use that `W` has rank one, or that `F` is a function field. The valuations are multiplicative, so a large additive value is a small multiplicative value.

The form of "immediate" is `Singularity.IsImmediateWithin` of `Singularity/Valuation/T1AlgebraicMaximal.lean`: each nonzero `z ∈ E(t)` has `a ∈ E` with `v(z - a) < v(z)`. This gives the two usual conditions. The value `v(z)` is the value of an element of `E`, and an element `z` with `v(z) = 1` has the residue of an element of `E`.

## Main results

* `Singularity.T9Immediate.valuation_aeval_sub_lt`: for a center `c₀` of the Taylor bound for a set `Z` and `g ∈ Z`, we have `v(g(t) - g(c₀)) < v(g(t))`.
* `Singularity.T9Immediate.exists_valuation_sub_lt`: each nonzero `z ∈ E(t)` has `a ∈ E` with `v(z - a) < v(z)`.
* `Singularity.T9Immediate.isImmediateWithin_adjoin` (F1): `E(t)|E` is immediate, with the hypotheses of Target T9.
* `Singularity.T9Immediate.exists_valuation_eq` and `Singularity.T9Immediate.exists_valuation_sub_lt_one`: the value group and the residue field of `E(t)` are those of `E`.

## The proof

The proof is the proof of the handbook. It uses the Taylor bound (`Singularity.T9TaylorBound.exists_isTaylorCenter`, Lemma 3.58.6) in place of Lemma 3.58.4, part 1.

1. Let `c₀` and `μ` be a center and a scale for `Z`, and put `t' = (t - c₀) / μ`. For `g ∈ Z` the Taylor formula gives `g(t) - g(c₀) = ∑_{i ≥ 1} g_i(c₀) μ^i t'^i`. Each term has a value less than `v(g(c₀)) = v(g(t))`, because `v(t') < 1`. So `v(g(t) - g(c₀)) < v(g(t))`.
2. Let `z = p(t) / q(t)` be a nonzero element of `E(t)`. Take a center `c₀` for `Z = {p, q}`, and put `a = p(c₀) / q(c₀)`. Then `(z - a) q(t) q(c₀) = (p(t) - p(c₀)) q(c₀) - p(c₀) (q(t) - q(c₀))`. By step 1 the right side has a value less than `v(p(t)) v(q(t))`. So `v(z - a) < v(p(t)) / v(q(t)) = v(z)`.

## References

* The handbook, Volume 9, Section 3.58 (the step of transcendental type), Lemma 3.58.4, part 3, Lemma 3.58.6 and Theorem 3.58.7.
* I. Kaplansky, "Maximal fields with valuations", Duke Math. J. 9 (1942), Theorem 2.
-/

open Finset Polynomial

namespace Singularity

namespace T9Immediate

variable {E F : Type*} [Field E] [Field F] [Algebra E F] {W : ValuationSubring F} {t : F}

/-- **The constant term is a good approximation.** Let `c₀` and `μ` be a center and a scale of the Taylor bound for the set `Z` (`Singularity.T9TaylorBound.IsTaylorCenter`), and let `g ∈ Z`. Then `v(g(t) - g(c₀)) < v(g(t))`. In additive notation, `ν(g(t) - g(c₀)) > ν(g(t))`. -/
theorem valuation_aeval_sub_lt {Z : Finset E[X]} {c₀ μ : E}
    (h : T9TaylorBound.IsTaylorCenter W t Z c₀ μ) {g : E[X]} (hg : g ∈ Z) :
    W.valuation (aeval t g - algebraMap E F (g.eval c₀)) < W.valuation (aeval t g) := by
  set t' := (t - algebraMap E F c₀) / algebraMap E F μ
  have hsum : aeval t g - algebraMap E F (g.eval c₀) = ∑ i ∈ range g.natDegree,
      algebraMap E F ((hasseDeriv (i + 1) g).eval c₀ * μ ^ (i + 1)) * t' ^ (i + 1) := by
    rw [h.aeval_eq_sum g, sum_range_succ']
    simp [t']
  rw [hsum]
  refine Valuation.map_sum_lt _ (h.valuation_aeval_ne_zero hg) fun i _ => ?_
  rw [Valuation.map_mul, Valuation.map_pow, ← h.valuation_eval_eq g hg]
  calc W.valuation (algebraMap E F ((hasseDeriv (i + 1) g).eval c₀ * μ ^ (i + 1))) *
        W.valuation t' ^ (i + 1)
      ≤ W.valuation (algebraMap E F ((hasseDeriv (i + 1) g).eval c₀ * μ ^ (i + 1))) :=
        mul_le_of_le_one_right' (pow_le_one' h.valuation_lt_one.le _)
    _ < W.valuation (algebraMap E F (g.eval c₀)) := h.valuation_term_lt g hg (i + 1) (by omega)

variable {c : ℕ → E}

/-- **An approximation from `E`** (Lemma 3.58.4, part 3). Let `t` be a limit of a pseudo Cauchy sequence `c` in `E` of transcendental type. Each nonzero `z ∈ E(t)` has `a ∈ E` with `v(z - a) < v(z)`. One can take `a = p(c₀) / q(c₀)` for `z = p(t) / q(t)` and a center `c₀` of the Taylor bound for `{p, q}`. -/
theorem exists_valuation_sub_lt (h : IsTranscendentalPseudoLimit W c t) {z : F}
    (hz : z ∈ IntermediateField.adjoin E {t}) (hz0 : z ≠ 0) :
    ∃ a : E, W.valuation (z - algebraMap E F a) < W.valuation z := by
  classical
  obtain ⟨p, q, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff E z).mp hz
  have hq : q ≠ 0 := fun h0 => hz0 (by rw [h0, map_zero, div_zero])
  have hp : p ≠ 0 := fun h0 => hz0 (by rw [h0, map_zero, zero_div])
  obtain ⟨c₀, μ, hc⟩ := T9TaylorBound.exists_isTaylorCenter h {p, q} (by simp [hp, hq])
  have hpZ : p ∈ ({p, q} : Finset E[X]) := mem_insert_self p {q}
  have hqZ : q ∈ ({p, q} : Finset E[X]) := mem_insert_of_mem (mem_singleton_self q)
  set P := aeval t p
  set Q := aeval t q
  set P₀ := algebraMap E F (p.eval c₀)
  set Q₀ := algebraMap E F (q.eval c₀)
  have hP : W.valuation P ≠ 0 := hc.valuation_aeval_ne_zero hpZ
  have hQ : W.valuation Q ≠ 0 := hc.valuation_aeval_ne_zero hqZ
  have hP₀ : W.valuation P₀ = W.valuation P := hc.valuation_eval_eq p hpZ
  have hQ₀ : W.valuation Q₀ = W.valuation Q := hc.valuation_eval_eq q hqZ
  have hQ0 : Q ≠ 0 := fun h0 => hQ (by rw [h0, map_zero])
  have hQ₀0 : Q₀ ≠ 0 := fun h0 => hQ (by rw [← hQ₀, h0, map_zero])
  refine ⟨p.eval c₀ / q.eval c₀, ?_⟩
  have hkey : (P / Q - algebraMap E F (p.eval c₀ / q.eval c₀)) * (Q * Q₀) =
      (P - P₀) * Q₀ - P₀ * (Q - Q₀) := by
    have e1 : P / Q * (Q * Q₀) = P * Q₀ := by
      rw [div_mul_eq_mul_div, div_eq_iff hQ0]
      ring
    have e2 : P₀ / Q₀ * (Q * Q₀) = P₀ * Q := by
      rw [div_mul_eq_mul_div, div_eq_iff hQ₀0]
      ring
    rw [map_div₀]
    change (P / Q - P₀ / Q₀) * (Q * Q₀) = _
    rw [sub_mul, e1, e2]
    ring
  have hnum : W.valuation ((P - P₀) * Q₀ - P₀ * (Q - Q₀)) < W.valuation P * W.valuation Q := by
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
    · rw [Valuation.map_mul, hQ₀]
      exact mul_lt_mul_of_pos_right (valuation_aeval_sub_lt hc hpZ) (zero_lt_iff.mpr hQ)
    · rw [Valuation.map_mul, hP₀]
      exact mul_lt_mul_of_pos_left (valuation_aeval_sub_lt hc hqZ) (zero_lt_iff.mpr hP)
  have hpos : 0 < W.valuation (Q * Q₀) := by
    rw [Valuation.map_mul, hQ₀]
    exact zero_lt_iff.mpr (mul_ne_zero hQ hQ)
  have hz' : W.valuation (P / Q) * W.valuation (Q * Q₀) = W.valuation P * W.valuation Q := by
    rw [map_div₀, Valuation.map_mul, hQ₀, div_mul_eq_mul_div, ← mul_assoc,
      mul_div_cancel_right₀ _ hQ]
  rw [← hz', ← hkey, Valuation.map_mul] at hnum
  exact lt_of_mul_lt_mul_right' hnum

/-- **The step of transcendental type is immediate** (box F1, Volume 9, Lemma 3.58.4, part 3, and Theorem 3.58.7 of the handbook). Let `E ⊆ F` be fields, let `W` be a valuation subring of `F`, and let `t ∈ F` be a limit of a pseudo Cauchy sequence `c` in `E` of transcendental type (the hypotheses of Target T9 on `c` and `t`). Then `E(t)|E` is immediate: each nonzero `z ∈ E(t)` has `a ∈ E` with `v(z - a) < v(z)`. -/
theorem isImmediateWithin_adjoin (hcs : IsPseudoCauchySeq W (fun n => algebraMap E F (c n)))
    (hlim : IsPseudoLimit W (fun n => algebraMap E F (c n)) t) (htt : IsTranscendentalType W c) :
    IsImmediateWithin W (Set.range (algebraMap E F)) (IntermediateField.adjoin E {t} : Set F) :=
  fun _ hz hz0 =>
    let ⟨a, ha⟩ := exists_valuation_sub_lt ⟨hcs, hlim, htt⟩ hz hz0
    ⟨algebraMap E F a, Set.mem_range_self a, ha⟩

/-- **No new values.** Let `t` be a limit of a pseudo Cauchy sequence `c` in `E` of transcendental type. Each nonzero `z ∈ E(t)` has the value of an element of `E`. -/
theorem exists_valuation_eq (h : IsTranscendentalPseudoLimit W c t) {z : F}
    (hz : z ∈ IntermediateField.adjoin E {t}) (hz0 : z ≠ 0) :
    ∃ a : E, W.valuation (algebraMap E F a) = W.valuation z := by
  obtain ⟨a, ha⟩ := exists_valuation_sub_lt h hz hz0
  refine ⟨a, ?_⟩
  rw [show algebraMap E F a = z - (z - algebraMap E F a) by ring]
  exact Valuation.map_sub_eq_of_lt_left _ ha

/-- **No new residues.** Let `t` be a limit of a pseudo Cauchy sequence `c` in `E` of transcendental type. Each `z ∈ E(t)` with `v(z) = 1` has `a ∈ E` with `v(z - a) < 1`. So `z` and `a` have the same residue. -/
theorem exists_valuation_sub_lt_one (h : IsTranscendentalPseudoLimit W c t) {z : F}
    (hz : z ∈ IntermediateField.adjoin E {t}) (hz1 : W.valuation z = 1) :
    ∃ a : E, W.valuation (z - algebraMap E F a) < 1 := by
  have hz0 : z ≠ 0 := fun h0 => by rw [h0, map_zero] at hz1; exact zero_ne_one hz1
  obtain ⟨a, ha⟩ := exists_valuation_sub_lt h hz hz0
  exact ⟨a, hz1 ▸ ha⟩

end T9Immediate

end Singularity
