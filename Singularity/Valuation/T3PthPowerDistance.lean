/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T9Kaplansky
import Singularity.Valuation.T3ClosureAction

/-!
# The distance to `E(u^p)`

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box B4 of the proof tree. It proves Lemma 7.3.6 of Volume 9 of the handbook (Lemma 6.6.4), and Steps 2 to 4 of the proof of Proposition 7.3.7 (Proposition 6.6.5).

## Main results

* `Singularity.T3PthPowerDistance.hasseDeriv_one_sub_expand`: Step 2 of the proof of Lemma 7.3.6. In characteristic `p` the first Hasse derivative of `g = X h(X^p) - f(X^p)` is `h(X^p)`.
* `Singularity.T3PthPowerDistance.exists_valuation_sub_lt`: Lemma 7.3.6. Let `(c n)` be a pseudo Cauchy sequence in `E` of transcendental type with the limit `u`. Then each `r ∈ E(u^p)` has `ν(u - r) < ν(u - c n)` for all large `n`.
* `Singularity.T3PthPowerDistance.exists_valuation_sub_lt_valuation`: Step 2 of the proof of Proposition 7.3.7. If `E` has the value group and the residue field of `Ω`, then each `y ≠ 0` in `Ω` has `c ∈ E` with `ν(y - c) > ν(y)`.
* `Singularity.T3PthPowerDistance.exists_isTranscendentalPseudoLimit`: Step 3 of the proof of Proposition 7.3.7. Let `E` be algebraically closed, and let the set `ν(u - E)` have no largest element. Then there is a pseudo Cauchy sequence in `E` of transcendental type with the limit `u`.
* `Singularity.T3PthPowerDistance.isApprox_of_isApprox_adjoin`: Steps 2 to 4 of the proof of Proposition 7.3.7. Let `E` be algebraically closed, with the value group and the residue field of `Ω`. If `E(u^p)` approximates `u`, then `E` approximates `u`.
* `Singularity.T3PthPowerDistance.mem_fieldClosure_of_isApprox_adjoin`: the same statement for `E = K̃`, the algebraic closure of `K` in `Ω`. If `K̃(u^p)` approximates `u`, then `u ∈ C`, the closure of `K̃`.

## The proof

Write `r = f(u^p)/h(u^p)` and put `g = X h(X^p) - f(X^p)`. In characteristic `p` the polynomials `f(X^p)` and `h(X^p)` have the derivative `0`, so `g' = h(X^p)`, and the first Hasse derivative is the derivative. Kaplansky's lemma (`Singularity.T9Kaplansky.exists_valuation_aeval_hasseDeriv_mul_lt`, with `i = 1`) gives `ν(g(u)) < ν(h(u^p)) + ν(u - c n)` for all large `n`. Since `g(u) = h(u^p)(u - r)`, this is the claim.

For Proposition 7.3.7, assume that `E` does not approximate `u`, and let `γ` bound the values `ν(u - b)`, `b ∈ E`. The value group and the residue field give a better approximation to each `b`, so the set `ν(u - E)` has no largest element (Step 2). A sequence `c n` in `E` whose values `ν(u - c n)` go down to the infimum of this set is a pseudo Cauchy sequence with the limit `u`. Each polynomial over `E` is a product of linear factors, and the value of each factor at `c n` is eventually its value at `u`. So the sequence is of transcendental type (Step 3). Lemma 7.3.6 then gives `ν(u - r) < ν(u - c n) ≤ γ` for each `r ∈ E(u^p)` (Step 4).

## The scope

* The pseudo Cauchy sequences are indexed by `ℕ`. In the handbook the index set is a well ordered set without a largest element. The valuation takes values in `ℝ≥0`, so a sequence is enough for Proposition 7.3.7, and Step 3 builds a sequence directly. So this file does not use Lemma 3.58.4.
* Step 1 of the proof of Proposition 7.3.7 shows that `k(x, u^p)` approximates `u`. It uses Lemma 6.2.3, part 1, and the quoted fact (F1). Step 1 and Proposition 7.3.7 are in `Singularity/Valuation/T3PBasisClosure.lean`.
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it, and it does not prove a part of a proof of it.

## References

* The handbook, Volume 9, Section 7.3, Lemma 7.3.6 (Lemma 6.6.4) and Proposition 7.3.7 (Proposition 6.6.5).
* The handbook, Volume 9, Lemma 3.58.3 (Kaplansky's lemma).
-/

open scoped NNReal Polynomial

open Polynomial IntermediateField

namespace Singularity

namespace T3PthPowerDistance

open T3ActionClosure T3ClosureAction T9Kaplansky

/-! ### Lemma 7.3.6 -/

section Distance

variable {E F : Type*} [Field E] [Field F] [Algebra E F] {p : ℕ} [Fact p.Prime] [CharP E p]

/-- **Step 1 of the proof of Lemma 7.3.6.** Each element `r` of `E(u^p)` is `f(u^p)/h(u^p)` with `h(u^p) ≠ 0`. -/
theorem exists_eq_div {u r : F} (hr : r ∈ E⟮u ^ p⟯) :
    ∃ f h : E[X], aeval (u ^ p) h ≠ 0 ∧ r = aeval (u ^ p) f / aeval (u ^ p) h := by
  obtain ⟨f, h, rfl⟩ := (mem_adjoin_simple_iff E r).1 hr
  by_cases hh : aeval (u ^ p) h = 0
  · exact ⟨0, 1, by simp, by simp [hh]⟩
  · exact ⟨f, h, hh, rfl⟩

omit [Fact p.Prime] in
/-- **Step 2 of the proof of Lemma 7.3.6.** In characteristic `p` the first Hasse derivative of `g = X h(X^p) - f(X^p)` is `h(X^p)`. -/
theorem hasseDeriv_one_sub_expand (f h : E[X]) :
    hasseDeriv 1 (X * expand E p h - expand E p f) = expand E p h := by
  simp [hasseDeriv_one, derivative_mul, derivative_expand]

variable {W : ValuationSubring F} {c : ℕ → E} {u : F}

/-- **Lemma 7.3.6** (Volume 9 of the handbook, which is Lemma 6.6.4). Let `E` have the characteristic `p`. Let `(c n)` be a pseudo Cauchy sequence in `E` of transcendental type, and let `u ∈ F` be a limit of it. Then for each `r ∈ E(u^p)` there is `N` with `ν(u - r) < ν(u - c n)` for each `n ≥ N`. In the multiplicative notation of Lean the inequality is `v(u - c n) < v(u - r)`. -/
theorem exists_valuation_sub_lt (hc : IsTranscendentalPseudoLimit W c u) {r : F}
    (hr : r ∈ E⟮u ^ p⟯) :
    ∃ N, ∀ n, N ≤ n → W.valuation (u - algebraMap E F (c n)) < W.valuation (u - r) := by
  obtain ⟨f, h, hh, rfl⟩ := exists_eq_div hr
  set g : E[X] := X * expand E p h - expand E p f
  have hg1 : hasseDeriv 1 g = expand E p h := hasseDeriv_one_sub_expand f h
  have hh0 : expand E p h ≠ 0 := by
    intro h0
    apply hh
    rw [← expand_aeval, h0, map_zero]
  have hg0 : g ≠ 0 := by
    intro h0
    apply hh0
    rw [← hg1, h0, map_zero]
  have hgu : aeval u g = aeval (u ^ p) h * (u - aeval (u ^ p) f / aeval (u ^ p) h) := by
    rw [mul_sub, mul_div_cancel₀ _ hh]
    simp only [g, map_sub, map_mul, aeval_X, expand_aeval]
    ring
  obtain ⟨N, hN⟩ := exists_valuation_aeval_hasseDeriv_mul_lt hc hg0
  refine ⟨N, fun n hn => ?_⟩
  have h1 := (hN n hn).2 1 le_rfl
  rw [hg1, pow_one, expand_aeval, hgu, Valuation.map_mul] at h1
  have hv : 0 < W.valuation (aeval (u ^ p) h) :=
    pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hh)
  exact (mul_lt_mul_iff_right₀ hv).1 h1

end Distance

/-! ### Proposition 7.3.7, Steps 2 to 4 -/

section Steps

variable {Ω : Type*} [Field Ω] (v : Valuation Ω ℝ≥0) {E : Type*} [Field E] [Algebra E Ω]

/-- **Step 2 of the proof of Proposition 7.3.7** (Volume 9 of the handbook, which is Proposition 6.6.5). Assume that each value of `Ω` is a value of `E`, and that each element of `Ω` of value `0` (in the additive notation) has a residue in `E`. Then each `y ≠ 0` in `Ω` has `c ∈ E` with `ν(y - c) > ν(y)`. Take `c₀ ∈ E` with `ν(c₀) = ν(y)`, and the residue `ζ ∈ E` of `y/c₀`; then `c = ζ c₀`. -/
theorem exists_valuation_sub_lt_valuation
    (hval : ∀ y : Ω, y ≠ 0 → ∃ c : E, v (algebraMap E Ω c) = v y)
    (hres : ∀ y : Ω, v y = 1 → ∃ c : E, v (y - algebraMap E Ω c) < 1) {y : Ω} (hy : y ≠ 0) :
    ∃ c : E, v (y - algebraMap E Ω c) < v y := by
  have hvy : v y ≠ 0 := (v.ne_zero_iff).2 hy
  obtain ⟨c, hc⟩ := hval y hy
  have hc0 : algebraMap E Ω c ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hc
    exact hvy hc.symm
  obtain ⟨ζ, hζ⟩ := hres (y / algebraMap E Ω c) (by rw [map_div₀, hc, div_self hvy])
  refine ⟨ζ * c, ?_⟩
  have e : y - algebraMap E Ω (ζ * c) =
      (y / algebraMap E Ω c - algebraMap E Ω ζ) * algebraMap E Ω c := by
    rw [map_mul, sub_mul, div_mul_cancel₀ _ hc0]
  rw [e, map_mul, hc]
  calc v (y / algebraMap E Ω c - algebraMap E Ω ζ) * v y < 1 * v y :=
        mul_lt_mul_of_pos_right hζ (pos_iff_ne_zero.2 hvy)
    _ = v y := one_mul _

/-- **Step 3 of the proof of Proposition 7.3.7** (Volume 9 of the handbook, which is Proposition 6.6.5). Let `E` be algebraically closed, and assume that the set of the values `ν(u - b)`, `b ∈ E`, has no largest element. Then there is a pseudo Cauchy sequence `(c n)` in `E` of transcendental type with the limit `u`. Take `c n` with `ν(u - c n)` strictly increasing to the supremum of the set. A polynomial over `E` is a product of linear factors `X - α`, and `ν(c n - α) = ν(u - α)` for all large `n`, so the value of the polynomial at `c n` is eventually constant. -/
theorem exists_isTranscendentalPseudoLimit [IsAlgClosed E] {u : Ω}
    (himm : ∀ b : E, ∃ b' : E, v (u - algebraMap E Ω b') < v (u - algebraMap E Ω b)) :
    ∃ c : ℕ → E, IsTranscendentalPseudoLimit v.valuationSubring c u := by
  classical
  set S : Set ℝ≥0 := Set.range fun b : E => v (u - algebraMap E Ω b)
  set s := sInf S
  have hlt : ∀ b : E, s < v (u - algebraMap E Ω b) := by
    intro b
    obtain ⟨b', hb'⟩ := himm b
    exact lt_of_le_of_lt (csInf_le (OrderBot.bddBelow S) ⟨b', rfl⟩) hb'
  have hex : ∀ x : ℝ≥0, s < x → ∃ b : E, v (u - algebraMap E Ω b) < x := by
    intro x hx
    obtain ⟨_, ⟨b, rfl⟩, hb⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _) hx
    exact ⟨b, hb⟩
  choose! g hg using hex
  let c : ℕ → E := fun n => Nat.rec (motive := fun _ => E) (g (s + 1))
    (fun n b => g (min (v (u - algebraMap E Ω b)) (s + 1 / ((n : ℝ≥0) + 1 + 1)))) n
  have hcs : ∀ n, c (n + 1) =
      g (min (v (u - algebraMap E Ω (c n))) (s + 1 / ((n : ℝ≥0) + 1 + 1))) := fun _ => rfl
  have hpos : ∀ n : ℕ, s < s + 1 / ((n : ℝ≥0) + 1) := fun n =>
    lt_add_of_pos_right _ (one_div_pos.2 (by positivity))
  have hc1 : ∀ n : ℕ, v (u - algebraMap E Ω (c n)) < s + 1 / ((n : ℝ≥0) + 1) := by
    rintro (_ | n)
    · have h0 : c 0 = g (s + 1) := rfl
      rw [h0]
      simpa using hg (s + 1) (lt_add_of_pos_right _ one_pos)
    · rw [hcs]
      refine lt_of_lt_of_le (hg _ (lt_min (hlt _) (hpos (n + 1) |>.trans_eq ?_))) ?_
      · push_cast
        ring_nf
      · refine (min_le_right _ _).trans_eq ?_
        push_cast
        ring_nf
  have hc2 : ∀ n, v (u - algebraMap E Ω (c (n + 1))) < v (u - algebraMap E Ω (c n)) := by
    intro n
    rw [hcs]
    refine lt_of_lt_of_le (hg _ (lt_min (hlt _) ?_)) (min_le_left _ _)
    have := hpos (n + 1)
    push_cast at this
    simpa [add_assoc, one_add_one_eq_two] using this
  have hanti : StrictAnti fun n => v (u - algebraMap E Ω (c n)) := strictAnti_nat_of_succ_lt hc2
  -- Each value `ν(u - α)` is eventually below the values `ν(u - c n)`.
  have hcα : ∀ α : E, ∃ N, ∀ n, N ≤ n → v (u - algebraMap E Ω (c n)) < v (u - algebraMap E Ω α) := by
    intro α
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (tsub_pos_of_lt (hlt α))
    refine ⟨N, fun n hn => (hc1 n).trans_le ?_⟩
    calc s + 1 / ((n : ℝ≥0) + 1) ≤ s + 1 / ((N : ℝ≥0) + 1) := by
          gcongr
      _ ≤ s + (v (u - algebraMap E Ω α) - s) := by gcongr
      _ = v (u - algebraMap E Ω α) := add_tsub_cancel_of_le (hlt α).le
  -- The differences.
  have hdiff : ∀ ρ σ, ρ < σ → v (algebraMap E Ω (c σ) - algebraMap E Ω (c ρ)) =
      v (u - algebraMap E Ω (c ρ)) := by
    intro ρ σ hρσ
    rw [show algebraMap E Ω (c σ) - algebraMap E Ω (c ρ) =
      (u - algebraMap E Ω (c ρ)) - (u - algebraMap E Ω (c σ)) by ring]
    exact Valuation.map_sub_eq_of_lt_left v (hanti hρσ)
  have hW := v.isEquiv_valuation_valuationSubring
  refine ⟨c, ⟨fun ρ σ τ hρσ hστ => ?_, fun ρ σ hρσ => ?_, fun f => ?_⟩⟩
  · apply (Valuation.isEquiv_iff_val_lt_val.1 hW).1
    show v (algebraMap E Ω (c τ) - algebraMap E Ω (c σ)) <
      v (algebraMap E Ω (c σ) - algebraMap E Ω (c ρ))
    rw [hdiff σ τ hστ, hdiff ρ σ hρσ]
    exact hanti hρσ
  · exact (hW.eq_iff.1 (hdiff ρ σ hρσ)).symm
  · -- The transcendental type.
    have hsplit := IsAlgClosed.splits f
    choose Nα hNα using hcα
    set N := f.roots.toFinset.sup Nα
    have hroot : ∀ α ∈ f.roots, ∀ n, N ≤ n →
        v (algebraMap E Ω (c n) - algebraMap E Ω α) = v (u - algebraMap E Ω α) := by
      intro α hα n hn
      have hle : Nα α ≤ N := Finset.le_sup (Multiset.mem_toFinset.2 hα)
      rw [show algebraMap E Ω (c n) - algebraMap E Ω α =
        (u - algebraMap E Ω α) - (u - algebraMap E Ω (c n)) by ring]
      exact Valuation.map_sub_eq_of_lt_left v (hNα α n (hle.trans hn))
    have key : ∀ n, N ≤ n → v (algebraMap E Ω (f.eval (c n))) =
        v (algebraMap E Ω f.leadingCoeff) *
          (f.roots.map fun α => v (u - algebraMap E Ω α)).prod := by
      intro n hn
      have e := congrArg (v.comap (algebraMap E Ω)) (hsplit.eval_eq_prod_roots (c n))
      rw [map_mul, map_multiset_prod, Multiset.map_map] at e
      refine e.trans (congrArg _ (congrArg Multiset.prod (Multiset.map_congr rfl fun α hα => ?_)))
      simp only [Function.comp_apply, Valuation.comap_apply, map_sub]
      exact hroot α hα n hn
    exact ⟨N, fun n hn => hW.eq_iff.1 ((key n hn).trans (key N le_rfl).symm)⟩

/-- **Steps 2 to 4 of the proof of Proposition 7.3.7** (Volume 9 of the handbook, which is Proposition 6.6.5). Let `E` be algebraically closed of characteristic `p`. Assume that each value of `Ω` is a value of `E`, and that each element of `Ω` of value `0` (in the additive notation) has a residue in `E`. If `E(u^p)` approximates `u`, then `E` approximates `u`. -/
theorem isApprox_of_isApprox_adjoin [IsAlgClosed E] {p : ℕ} [Fact p.Prime] [CharP E p]
    (hval : ∀ y : Ω, y ≠ 0 → ∃ c : E, v (algebraMap E Ω c) = v y)
    (hres : ∀ y : Ω, v y = 1 → ∃ c : E, v (y - algebraMap E Ω c) < 1) {u : Ω}
    (hu : IsApprox v (E⟮u ^ p⟯ : Set Ω) u) : IsApprox v (Set.range (algebraMap E Ω)) u := by
  by_contra hfar
  unfold IsApprox at hfar
  push_neg at hfar
  obtain ⟨γ, hγ, hfar⟩ := hfar
  have hfar' : ∀ b : E, γ ≤ v (u - algebraMap E Ω b) := fun b => hfar _ ⟨b, rfl⟩
  -- Step 2: the set of the values `ν(u - b)` has no largest element.
  have himm : ∀ b : E, ∃ b' : E, v (u - algebraMap E Ω b') < v (u - algebraMap E Ω b) := by
    intro b
    have hne : u - algebraMap E Ω b ≠ 0 := by
      intro h0
      have h1 := hfar' b
      rw [h0, map_zero] at h1
      exact hγ.not_ge h1
    obtain ⟨c, hc⟩ := exists_valuation_sub_lt_valuation v hval hres hne
    exact ⟨b + c, by rwa [map_add, ← sub_sub]⟩
  -- Step 3: a pseudo Cauchy sequence of transcendental type.
  obtain ⟨c, hc⟩ := exists_isTranscendentalPseudoLimit v himm
  -- Step 4: Lemma 7.3.6.
  obtain ⟨r, hr, hvr⟩ := hu γ hγ
  obtain ⟨N, hN⟩ := exists_valuation_sub_lt hc hr
  have h1 := (Valuation.isEquiv_iff_val_lt_val.1 v.isEquiv_valuation_valuationSubring).2
    (hN N le_rfl)
  exact (lt_of_le_of_lt (hfar' (c N)) h1).not_gt hvr

/-- **Steps 2 to 4 of the proof of Proposition 7.3.7, for `K̃`** (Volume 9 of the handbook, which is Proposition 6.6.5). Let `Ω` be algebraically closed of characteristic `p`, and let `K̃` be the algebraic closure of `K` in `Ω`. Assume that each value of `Ω` is a value of `K̃`, and that each element of `Ω` of value `0` (in the additive notation) has a residue in `K̃`. If `K̃(u^p)` approximates `u`, then `u` lies in the closure `C` of `K̃`. -/
theorem mem_fieldClosure_of_isApprox_adjoin [IsAlgClosed Ω] (K : Type*) [Field K] [Algebra K Ω]
    {p : ℕ} [Fact p.Prime] [CharP Ω p]
    (hval : ∀ y : Ω, y ≠ 0 → ∃ c ∈ algebraicClosure K Ω, v c = v y)
    (hres : ∀ y : Ω, v y = 1 → ∃ c ∈ algebraicClosure K Ω, v (y - c) < 1) {u : Ω}
    (hu : IsApprox v ((algebraicClosure K Ω)⟮u ^ p⟯ : Set Ω) u) :
    u ∈ fieldClosure v (algebraicClosure K Ω) := by
  have : CharP (algebraicClosure K Ω) p :=
    (RingHom.charP_iff_charP (algebraMap (algebraicClosure K Ω) Ω) p).2 inferInstance
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  have h := isApprox_of_isApprox_adjoin v (E := algebraicClosure K Ω)
    (fun y hy => by
      obtain ⟨c, hc, hcv⟩ := hval y hy
      exact ⟨⟨c, hc⟩, hcv⟩)
    (fun y hy => by
      obtain ⟨c, hc, hcv⟩ := hres y hy
      exact ⟨⟨c, hc⟩, hcv⟩) hu
  refine mem_approxClosure_of_isApprox v fun γ hγ => ?_
  obtain ⟨_, ⟨b, rfl⟩, hb⟩ := h γ hγ
  exact ⟨_, le_approxClosure v _ (RingHom.mem_fieldRange.2 ⟨b, rfl⟩), hb⟩

end Steps

end T3PthPowerDistance

end Singularity
