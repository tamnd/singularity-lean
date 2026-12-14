/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5ExchangeStep
import Singularity.Valuation.T9Kaplansky

/-!
# An exchange of Target T5 has at most one step

This file is part of the Lean work on Target T5 (milestone S13, issue #678), block (a) of box G8. It proves the core of Proposition 9.5.57, Theorem 9.5.58 and Corollary 9.5.59 of Volume 9 of the handbook, for the exchange of Definition 9.5.51 in the Lean form of `Singularity/Valuation/T5ExchangeStep.lean`.

The notation is the notation of `Singularity/Valuation/T5ExchangeStep.lean`. The values are in multiplicative notation. So the additive statement `ν(u - P(c)) = d ν(v - c)` is `W.valuation (u - P(c)) = W.valuation (v - c) ^ d`. The approximation type of an element `z` over `K₀` is transcendental if `z` is a limit of a pseudo Cauchy sequence `cs` in `K₀` of transcendental type. This is `Singularity.IsTranscendentalPseudoLimit W cs z` (Lemma 3.58.4 and Remark 3.58.10, condition (iii)).

1. **The distance identity of a step** (Proposition 9.5.57, part 1). Let a step have the base generator `y`, the element `t` and the polynomial `g = P(X) - y`. Then `g` and `P` have the same degree `d` (`IsExchangeStep.natDegree_eq`), and `W.valuation (y - P(c)) = W.valuation (t - c) ^ d` for each `c ∈ K₀` (`IsExchangeStep.valuation_sub_aeval_eq_pow`). This is Proposition 3.59.4, part 4, for the element `c` of the henselization of the base (`Singularity.T5SettingS.SettingS.valuation_aeval_of_mem_henselization`).
2. **Kaplansky's lemma against an almost fixed point** (the core of Theorem 9.5.58). Let `θ` be a limit of a pseudo Cauchy sequence `cs` in `K₀` of transcendental type, let `R ∈ K₀[X]` with `R(θ) = u`, and assume `W.valuation (R(cs n) - u) = L * W.valuation (θ - cs n) ^ d` with `d ≥ 2`, and that `u` and `θ` have the same distances to the elements `cs n`. Then we have a contradiction (`false_of_valuation_sub_eq_mul_pow`). The value of `R - X` at `θ` is the value of `u - θ`, and it is smaller than each `W.valuation (θ - cs n)`. At `cs n` the value of `R - X` is at least `W.valuation (θ - cs n)` for one of each two consecutive indices. Kaplansky's lemma (`Singularity.T9Kaplansky.exists_valuation_eval_eq_aeval`) says that the two values are eventually equal.
3. **No step after the first** (Theorem 9.5.58). Let `u` and `v` have the same distances to `K₀`, and let `v` have transcendental approximation type over `K₀`. Then no exchange step on side 1 and no exchange step on side 2 starts at the pointed state `(au + b, a'v + b')` with `a, a' ∈ K₀ˣ` and `b, b' ∈ K₀` (`IsExchangeStep.false_of_affine`, `IsStep.false_of_affine`). In particular no exchange step starts at `(u, v)` (`IsExchangeStep.false_of_valuation_sub_eq`, `IsStep.false_of_valuation_sub_eq`).
4. **Every exchange has at most one step** (Corollary 9.5.59). Let the element `e₁` of the first step of an exchange have transcendental approximation type over `K₀`. Then no step starts at the end of a step, also after an affine change of the generators (`IsStep.not_isStep_affine`, part 2). No step starts at the pointed state after the first step (`IsExchange.not_isStep`), the exchange has at most one step (`IsExchange.le_one`), and an exchange with one step stops (`IsExchange.stops`, part 1).

## Main results

* `IsExchangeStep.natDegree_eq`, `IsExchangeStep.two_le_natDegree_P` and `IsExchangeStep.valuation_sub_aeval_eq_pow`: Proposition 9.5.57, part 1.
* `false_of_valuation_sub_eq_mul_pow`: the core of Theorem 9.5.58, Step 3.
* `IsExchangeStep.false_of_affine`, `IsExchangeStep.false_of_valuation_sub_eq`, `IsStep.false_of_affine` and `IsStep.false_of_valuation_sub_eq`: Theorem 9.5.58.
* `IsStep.not_isStep_affine`, `IsExchange.not_isStep`, `IsExchange.le_one` and `IsExchange.stops`: Corollary 9.5.59, parts 1 and 2.

## The hypothesis

The results of parts 3 and 4 take the transcendental approximation type of the element over `K₀` as the hypothesis `hT`: the element is a limit of a pseudo Cauchy sequence in `K₀` of transcendental type. The handbook proves this in Proposition 9.5.57, part 2, from Setting RF, Remark 3.58.10 and Lemma 3.58.4, part 2. This step is not in Lean. The proof of Theorem 9.5.58 in the handbook also uses that the values of the sequence are cofinal in the distance to `K₀`. The proof here does not need it. It uses only that the values `W.valuation (θ - cs n)` decrease strictly.

## What is not proved

* Proposition 9.5.57, part 2 (the transcendental approximation type of `v` over `K₀` and `dist(u, K₀) = d dist(v, K₀)`), and part 3 (`λ₁ = d dist(t₂, K₀)` for a first step) are not proved. The first claim of part 2 is the hypothesis `hT`.
* Corollary 9.5.59, part 2, is stated for two consecutive steps (`IsStep.not_isStep_affine`), not for sequences of steps. The form `g = P(X) - λu` of part 2 and part 3 are not stated.
* Theorem 9.5.52, part 1, the claim that `v` is transcendental over `U`, the definition of (TERM) with cell 4, box G8, Target T5 and `Res(p, 4)` stay open.

## References

* The handbook, Volume 9, Proposition 9.5.57, Theorem 9.5.58 and Corollary 9.5.59.
* The handbook, Volume 9, Definition 9.5.51 and Theorem 9.5.52.
* The handbook, Volume 9, Lemma 3.58.4, Remark 3.58.10 and Proposition 3.59.4, part 4.
* I. Kaplansky, "Maximal fields with valuations", Duke Math. J. 9 (1942).
* The plan of Target T5 (issue #678): block (a) of box G8.
-/

open Polynomial IntermediateField

namespace Singularity

namespace T5ExchangeOneStep

open T5SettingS T5ExchangeStep

/-! ### Kaplansky's lemma against an almost fixed point -/

section Core

/-- **Two consecutive values.** Let `d ≥ 2`, `0 < T' < T` and `L` be values. Then `L * T ^ d ≠ T` or `L * T' ^ d ≠ T'`. In additive notation, `ℓ + d γ = γ` holds for at most one of two different values `γ`. -/
theorem mul_pow_ne_or {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {L T T' : Γ₀} {d : ℕ}
    (hd : 2 ≤ d) (h0 : T' ≠ 0) (hlt : T' < T) : L * T ^ d ≠ T ∨ L * T' ^ d ≠ T' := by
  by_contra hc
  rw [not_or, not_not, not_not] at hc
  obtain ⟨h1, h2⟩ := hc
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  have hT0 : T ≠ 0 := (lt_of_le_of_lt zero_le hlt).ne'
  have k1 : L * T ^ e = 1 :=
    mul_right_cancel₀ hT0 (by rw [mul_assoc, ← pow_succ, h1, one_mul])
  have k2 : L * T' ^ e = 1 :=
    mul_right_cancel₀ h0 (by rw [mul_assoc, ← pow_succ, h2, one_mul])
  have hL : L ≠ 0 := by
    rintro rfl
    rw [zero_mul] at k1
    exact zero_ne_one k1
  have k3 : T' ^ e = T ^ e := mul_left_cancel₀ hL (k2.trans k1.symm)
  exact (pow_lt_pow_left₀ hlt zero_le (by omega : e ≠ 0)).ne k3

variable {E F : Type*} [Field E] [Field F] [Algebra E F] {W : ValuationSubring F}

/-- **The same distances give the same limits.** Let `z` be a limit of the pseudo Cauchy sequence `cs` in `E` of transcendental type, and let `z'` have the distances of `z` to the elements `cs n`. Then `z'` is a limit of `cs` too. -/
theorem isTranscendentalPseudoLimit_of_valuation_sub_eq {cs : ℕ → E} {z z' : F}
    (hT : IsTranscendentalPseudoLimit W cs z)
    (h : ∀ n, W.valuation (z' - algebraMap E F (cs n)) = W.valuation (z - algebraMap E F (cs n))) :
    IsTranscendentalPseudoLimit W cs z' where
  pseudoCauchy := hT.pseudoCauchy
  pseudoLimit := fun ρ σ hρσ => (h ρ).trans (hT.pseudoLimit ρ σ hρσ)
  transcendentalType := hT.transcendentalType

/-- **No polynomial almost fixes a limit of transcendental type** (Volume 9, Theorem 9.5.58, Step 3, by Lemma 3.58.4, part 1). Let `θ` be a limit of a pseudo Cauchy sequence `cs` in `E` of transcendental type. Let `R ∈ E[X]` with `R(θ) = u`, let `d ≥ 2`, and let `L` be a value. Assume that `W.valuation (R(cs n) - u) = L * W.valuation (θ - cs n) ^ d` for each `n`, and that `u` and `θ` have the same distances to the elements `cs n`. Then we have a contradiction.

In additive notation, `ν(u - θ) ≥ γ_{n+1} > γ_n` for each `n`. For one of each two consecutive indices, `ℓ + d γ_n ≠ γ_n`, and `(R - X)(cs n) = (R(cs n) - u) + (θ - cs n) + (u - θ)` has the value `min(ℓ + d γ_n, γ_n) < ν(u - θ) = ν((R - X)(θ))`. By Kaplansky's lemma these two values are equal for each large `n`. -/
theorem false_of_valuation_sub_eq_mul_pow {cs : ℕ → E} {θ u : F}
    (hT : IsTranscendentalPseudoLimit W cs θ) {R : E[X]} (hR : aeval θ R = u) {d : ℕ}
    (hd : 2 ≤ d) (L : W.ValueGroup)
    (hval : ∀ n, W.valuation (algebraMap E F (R.eval (cs n)) - u) =
      L * W.valuation (θ - algebraMap E F (cs n)) ^ d)
    (hsame : ∀ n, W.valuation (u - algebraMap E F (cs n)) =
      W.valuation (θ - algebraMap E F (cs n))) : False := by
  have hanti : StrictAnti fun n => W.valuation (θ - algebraMap E F (cs n)) := hT.strictAnti
  have huθ : ∀ n, W.valuation (u - θ) < W.valuation (θ - algebraMap E F (cs n)) := fun n => by
    have h1 := Valuation.map_sub W.valuation (u - algebraMap E F (cs (n + 1)))
      (θ - algebraMap E F (cs (n + 1)))
    rw [sub_sub_sub_cancel_right, hsame, max_self] at h1
    exact h1.trans_lt (hanti (Nat.lt_succ_self n))
  have key : ∀ n, L * W.valuation (θ - algebraMap E F (cs n)) ^ d ≠
      W.valuation (θ - algebraMap E F (cs n)) →
      W.valuation (u - θ) < W.valuation (algebraMap E F ((R - X).eval (cs n))) := by
    intro n hne
    have hsplit : algebraMap E F ((R - X).eval (cs n)) =
        ((algebraMap E F (R.eval (cs n)) - u) + (θ - algebraMap E F (cs n))) + (u - θ) := by
      rw [eval_sub, eval_X, map_sub]
      ring
    have h1 : W.valuation ((algebraMap E F (R.eval (cs n)) - u) + (θ - algebraMap E F (cs n))) =
        max (L * W.valuation (θ - algebraMap E F (cs n)) ^ d)
          (W.valuation (θ - algebraMap E F (cs n))) := by
      rw [Valuation.map_add_of_distinct_val _ (by rw [hval]; exact hne), hval]
    have h2 : W.valuation (u - θ) <
        W.valuation ((algebraMap E F (R.eval (cs n)) - u) + (θ - algebraMap E F (cs n))) := by
      rw [h1]
      exact (huθ n).trans_le (le_max_right _ _)
    rw [hsplit, Valuation.map_add_eq_of_lt_left _ h2]
    exact h2
  obtain ⟨N, hN⟩ := T9Kaplansky.exists_valuation_eval_eq_aeval hT (R - X)
  have hQ : W.valuation (aeval θ (R - X)) = W.valuation (u - θ) := by
    rw [map_sub, aeval_X, hR]
  have h0 : W.valuation (θ - algebraMap E F (cs (N + 1))) ≠ 0 :=
    (lt_of_le_of_lt zero_le (hanti (Nat.lt_succ_self (N + 1)))).ne'
  rcases mul_pow_ne_or (L := L) hd h0 (hanti (Nat.lt_succ_self N)) with hne | hne
  · exact (key N hne).ne' ((hN N le_rfl).trans hQ)
  · exact (key (N + 1) hne).ne' ((hN (N + 1) (Nat.le_succ N)).trans hQ)

end Core

/-! ### Proposition 9.5.57, part 1 -/

namespace IsExchangeStep

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {W : ValuationSubring Ω}
  {K₀ Fh : IntermediateField K Ω} {y t : Ω} {c : ℕ → Ω} {g : (genField K₀ y)[X]} {P : K₀[X]}
  {η : Ω}

/-- **The degree of a step** (Volume 9, Proposition 9.5.57). The polynomial `g = P(X) - y` of a step and the polynomial `P` have the same degree `d`. -/
theorem natDegree_eq (h : IsExchangeStep W K₀ Fh y t c g P η) : g.natDegree = P.natDegree := by
  have hmap : g.map (algebraMap (genField K₀ y) Ω) = P.map (algebraMap K₀ Ω) - C y := by
    refine Polynomial.funext fun z => ?_
    rw [eval_map_algebraMap, eval_sub, eval_map_algebraMap, eval_C, h.aeval_eq]
  have h1 := congrArg natDegree hmap
  rwa [natDegree_map, natDegree_sub_C, natDegree_map] at h1

/-- **The degree of `P` is at least two** (Volume 9, Proposition 9.5.57, from Proposition 3.59.4, part 3). -/
theorem two_le_natDegree_P (h : IsExchangeStep W K₀ Fh y t c g P η) : 2 ≤ P.natDegree :=
  natDegree_eq h ▸ h.two_le_natDegree

/-- **The distance identity of a step** (Volume 9, Proposition 9.5.57, part 1). Let `d` be the degree of `P`. For each `c ∈ K₀`, `W.valuation (y - P(c)) = W.valuation (t - c) ^ d`. In additive notation, `ν(u - P(c)) = d ν(v - c)` for a step on side 1. This is Proposition 3.59.4, part 4, for `c` in the henselization of the base. -/
theorem valuation_sub_aeval_eq_pow (h : IsExchangeStep W K₀ Fh y t c g P η) {d : Ω}
    (hd : d ∈ K₀) : W.valuation (y - aeval d P) = W.valuation (t - d) ^ P.natDegree := by
  have h1 := h.settingS.valuation_aeval_of_mem_henselization (h.le_henselization hd)
  rw [h.aeval_eq, natDegree_eq h, Valuation.map_sub_swap] at h1
  exact h1

/-! ### Theorem 9.5.58 -/

/-- **No step from an affine image of a state with equal distances** (Volume 9, Theorem 9.5.58). Let `u` and `v` have the same distances to `K₀`, and let `v` be a limit of a pseudo Cauchy sequence `cs` in `K₀` of transcendental type. Let `a, a' ∈ K₀ˣ` and `b, b' ∈ K₀`. Then no exchange step has the base generator `y = au + b` and the element `t = a'v + b'`.

The proof puts `θ = (η - b') / a'` and `R(X) = (P(a'X + b') - b) / a`. Then `R(θ) = u`, the element `θ` has the distances of `v` to `K₀`, and Proposition 9.5.57, part 1, gives `ν(R(c) - u) = ℓ + d ν(θ - c)` with `ℓ = d ν(a') - ν(a)`. This contradicts `false_of_valuation_sub_eq_mul_pow`. -/
theorem false_of_affine (h : IsExchangeStep W K₀ Fh y t c g P η) {u v : Ω} {a a' b b' : K₀}
    (ha : a ≠ 0) (ha' : a' ≠ 0) (hy : y = a * u + b) (ht : t = a' * v + b')
    (hsame : ∀ d ∈ K₀, W.valuation (u - d) = W.valuation (v - d)) {cs : ℕ → K₀}
    (hT : IsTranscendentalPseudoLimit W cs v) : False := by
  have ha0 : (a : Ω) ≠ 0 := by exact_mod_cast ha
  have ha'0 : (a' : Ω) ≠ 0 := by exact_mod_cast ha'
  set θ : Ω := (a' : Ω)⁻¹ * (η - b') with hθdef
  have hηθ : η = a' * θ + b' := by
    rw [hθdef]
    field_simp
    ring
  have hθ : ∀ e : K₀, W.valuation (θ - e) = W.valuation (v - e) := by
    intro e
    have h1 := h.valuation_sub_eq_of_mem (a' * e + b').2
    have e1 : η - ((a' * e + b' : K₀) : Ω) = a' * (θ - e) := by
      rw [hηθ]
      push_cast
      ring
    have e2 : t - ((a' * e + b' : K₀) : Ω) = a' * (v - e) := by
      rw [ht]
      push_cast
      ring
    rw [e1, e2, Valuation.map_mul, Valuation.map_mul] at h1
    exact mul_left_cancel₀ ((Valuation.ne_zero_iff _).2 ha'0) h1
  have hθT : IsTranscendentalPseudoLimit W cs θ :=
    isTranscendentalPseudoLimit_of_valuation_sub_eq hT fun n => hθ (cs n)
  set R : K₀[X] := C a⁻¹ * (P.comp (C a' * X + C b') - C b) with hRdef
  have hRe : ∀ z : Ω, aeval z R = (a : Ω)⁻¹ * (aeval ((a' : Ω) * z + b') P - b) := by
    intro z
    simp only [hRdef, map_mul, map_sub, map_add, aeval_C, aeval_X, aeval_comp,
      IntermediateField.algebraMap_apply, IntermediateField.coe_inv]
  have hRθ : aeval θ R = u := by
    rw [hRe, ← hηθ, h.aeval_P_root, hy]
    field_simp
    ring
  have hval : ∀ n, W.valuation (algebraMap K₀ Ω (R.eval (cs n)) - u) =
      W.valuation (a : Ω)⁻¹ * W.valuation (a' : Ω) ^ P.natDegree *
        W.valuation (θ - algebraMap K₀ Ω (cs n)) ^ P.natDegree := by
    intro n
    rw [← aeval_algebraMap_apply_eq_algebraMap_eval, hRe, IntermediateField.algebraMap_apply]
    have e1 : (a : Ω)⁻¹ * (aeval ((a' : Ω) * (cs n : Ω) + b') P - b) - u =
        (a : Ω)⁻¹ * -(y - aeval ((a' * cs n + b' : K₀) : Ω) P) := by
      rw [hy]
      push_cast
      field_simp
      ring
    have e2 : t - ((a' * cs n + b' : K₀) : Ω) = a' * (v - cs n) := by
      rw [ht]
      push_cast
      ring
    rw [e1, Valuation.map_mul, Valuation.map_neg, valuation_sub_aeval_eq_pow h (a' * cs n + b').2,
      e2, Valuation.map_mul, mul_pow, hθ, map_inv₀, mul_assoc]
  exact false_of_valuation_sub_eq_mul_pow hθT hRθ (two_le_natDegree_P h) _ hval fun n =>
    (hsame _ (cs n).2).trans (hθ (cs n)).symm

/-- **No step from a state with equal distances** (Volume 9, Theorem 9.5.58, the case `a = a' = 1`, `b = b' = 0`). Let the base generator `y` and the element `t` of an exchange step have the same distances to `K₀`. Then `t` is not a limit of a pseudo Cauchy sequence in `K₀` of transcendental type. -/
theorem false_of_valuation_sub_eq (h : IsExchangeStep W K₀ Fh y t c g P η)
    (hsame : ∀ d ∈ K₀, W.valuation (y - d) = W.valuation (t - d)) {cs : ℕ → K₀}
    (hT : IsTranscendentalPseudoLimit W cs t) : False :=
  false_of_affine h (b := 0) (b' := 0) one_ne_zero one_ne_zero (by simp) (by simp) hsame hT

end IsExchangeStep

section Step

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {W : ValuationSubring Ω}
  {K₀ Fh : IntermediateField K Ω}

/-- **No step on either side from an affine image** (Volume 9, Theorem 9.5.58). Let `u` and `v` have the same distances to `K₀`, and let `v` be a limit of a pseudo Cauchy sequence in `K₀` of transcendental type. Let `a, a' ∈ K₀ˣ` and `b, b' ∈ K₀`. Then no exchange step on side 1 and no exchange step on side 2 starts at the pointed state `(au + b, a'v + b')`. -/
theorem IsStep.false_of_affine {s : Side} {u₀ v₀ u' v' : Ω} (hs : IsStep W K₀ Fh s u₀ v₀ u' v')
    {u v : Ω} {a a' b b' : K₀} (ha : a ≠ 0) (ha' : a' ≠ 0) (hu : u₀ = a * u + b)
    (hv : v₀ = a' * v + b') (hsame : ∀ d ∈ K₀, W.valuation (u - d) = W.valuation (v - d))
    {cs : ℕ → K₀} (hT : IsTranscendentalPseudoLimit W cs v) : False := by
  obtain ⟨c, g, P, h⟩ := hs.exists_isExchangeStep
  cases s
  · exact IsExchangeStep.false_of_affine h ha ha' hu hv hsame hT
  · exact IsExchangeStep.false_of_affine h ha' ha hv hu (fun d hd => (hsame d hd).symm)
      (isTranscendentalPseudoLimit_of_valuation_sub_eq hT fun n => hsame _ (cs n).2)

/-- **No step on either side from a state with equal distances** (Volume 9, Theorem 9.5.58, the last claim). Let `u` and `v` have the same distances to `K₀`, and let `v` be a limit of a pseudo Cauchy sequence in `K₀` of transcendental type. Then no exchange step starts at the pointed state `(u, v)`. -/
theorem IsStep.false_of_valuation_sub_eq {s : Side} {u v u' v' : Ω}
    (hs : IsStep W K₀ Fh s u v u' v') (hsame : ∀ d ∈ K₀, W.valuation (u - d) = W.valuation (v - d))
    {cs : ℕ → K₀} (hT : IsTranscendentalPseudoLimit W cs v) : False :=
  IsStep.false_of_affine hs (b := 0) (b' := 0) one_ne_zero one_ne_zero (by simp) (by simp)
    hsame hT

/-! ### Corollary 9.5.59 -/

/-- **No second step, also after an affine change** (Volume 9, Corollary 9.5.59, part 2). Let a step on the side `s` go from `(u, v)` to `(u₁, v₁)`, and let its element be a limit of a pseudo Cauchy sequence in `K₀` of transcendental type. Let `a, a' ∈ K₀ˣ` and `b, b' ∈ K₀`. Then no exchange step on any side starts at `(au₁ + b, a'v₁ + b')`. -/
theorem IsStep.not_isStep_affine {s s' : Side} {u v u₁ v₁ u'' v'' : Ω}
    (hs : IsStep W K₀ Fh s u v u₁ v₁) {cs : ℕ → K₀}
    (hT : IsTranscendentalPseudoLimit W cs (s.element u v)) {a a' b b' : K₀} (ha : a ≠ 0)
    (ha' : a' ≠ 0) : ¬ IsStep W K₀ Fh s' (a * u₁ + b) (a' * v₁ + b') u'' v'' := fun hs' => by
  have he : ∀ d ∈ K₀, W.valuation (u₁ - d) = W.valuation (s.element u v - d) ∧
      W.valuation (v₁ - d) = W.valuation (s.element u v - d) := fun _ hd =>
    hs.valuation_sub_eq_element hd
  exact IsStep.false_of_affine hs' ha ha' rfl rfl (fun d hd => (he d hd).1.trans (he d hd).2.symm)
    (isTranscendentalPseudoLimit_of_valuation_sub_eq hT fun n => (he _ (cs n).2).2)

namespace IsExchange

variable {t₁ t₂ : Ω} {r : ℕ∞} {side : ℕ → Side} {u v : ℕ → Ω}

/-- **No step after the first** (Volume 9, Corollary 9.5.59, part 1). Let the element `e₁` of the first step of an exchange be a limit of a pseudo Cauchy sequence in `K₀` of transcendental type. Then no exchange step on any side starts at the pointed state `(u 1, v 1)` where the first step ends. -/
theorem not_isStep (hx : IsExchange W K₀ Fh t₁ t₂ r side u v) (hr : 1 ≤ r) {cs : ℕ → K₀}
    (hT : IsTranscendentalPseudoLimit W cs (firstElement side u v)) (s : Side) (u' v' : Ω) :
    ¬ IsStep W K₀ Fh s (u 1) (v 1) u' v' := fun hs => by
  have he : ∀ d ∈ K₀, W.valuation (u 1 - d) = W.valuation (firstElement side u v - d) ∧
      W.valuation (v 1 - d) = W.valuation (firstElement side u v - d) := fun _ hd =>
    hx.valuation_sub_eq_firstElement (n := 1) le_rfl (by exact_mod_cast hr) hd
  exact IsStep.false_of_valuation_sub_eq hs (fun d hd => (he d hd).1.trans (he d hd).2.symm)
    (isTranscendentalPseudoLimit_of_valuation_sub_eq hT fun n => (he _ (cs n).2).2)

/-- **Every exchange has at most one step** (Volume 9, Corollary 9.5.59, part 1). Let the element `e₁` of the first step of an exchange be a limit of a pseudo Cauchy sequence in `K₀` of transcendental type. Then the exchange has at most one step: `r ≤ 1`. -/
theorem le_one (hx : IsExchange W K₀ Fh t₁ t₂ r side u v) {cs : ℕ → K₀}
    (hT : IsTranscendentalPseudoLimit W cs (firstElement side u v)) : r ≤ 1 := by
  by_contra h
  have h' : 1 < r := not_le.1 h
  exact not_isStep hx h'.le hT (side 1) _ _ (hx.step 1 (by exact_mod_cast h'))

/-- **An exchange with one step stops** (Volume 9, Corollary 9.5.59, part 1). Let an exchange have one step, and let the element `e₁` of this step be a limit of a pseudo Cauchy sequence in `K₀` of transcendental type. Then no exchange step on the other side starts at its last pointed state. -/
theorem stops (hx : IsExchange W K₀ Fh t₁ t₂ r side u v) (hr : r = 1) {cs : ℕ → K₀}
    (hT : IsTranscendentalPseudoLimit W cs (firstElement side u v)) :
    Stops W K₀ Fh r side u v :=
  ⟨0, by simp [hr], fun u' v' => not_isStep hx hr.ge hT _ u' v'⟩

end IsExchange

end Step

end T5ExchangeOneStep

end Singularity
