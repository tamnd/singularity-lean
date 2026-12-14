/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T4TaylorBound
import Singularity.Valuation.T4Assembly

/-!
# The perturbation inside the completion

This file is a step to Target T4 of the milestone S12 (issue #676). It proves the perturbation inside the completion (Volume 9, Lemma 3.57.4 of the handbook) for the system `(t₁, x₁, ..., xₘ)`, with a perturbation of `t₁` only, as Step 5 of the proof of Theorem 3.57.5 uses it. It also proves the dense case `λ = ∞` (Step 4 of that proof, with Lemma 3.57.3, part 1).

## The setting

Let `k` be an algebraically closed field of characteristic `p > 0`, let `F` be a field over `k`, and let `V` be a valuation ring of `F` of dimension 1 that contains `k`. We use multiplicative notation: a smaller value means that two elements are nearer. Let `(x, t₁)` be the data of Target T4 (`Singularity.IsCompleteOverFirstLevel`): the values of `x` are linearly independent over `ℚ`, the field `L = k(x, t₁)` is immediate over `K₀ = k(x)`, and `L` is dense in `F`. Let `λ` be the distance of `t₁` from `K₀`.

## Main results

* `Singularity.T4Perturbation.denseSubfield_monomial_of_infinite_distance`: if `λ = ∞`, that is, `t₁` is a limit of elements of `K₀`, then `K₀` is dense in `F`.
* `Singularity.T4Perturbation.exists_valuation_sub_lt_of_near`: let `e ∈ F` have `v(e) ≤ v(t₁ - c)` for each `c ∈ K₀`, and let `z ∈ F` have `v(z - t₁) < v(e)`. In additive notation, `ν(e) ≥ λ` and `ν(z - t₁) > ν(e)`. Then `t₁` is a limit of elements of `k(x, z)`.
* `Singularity.T4Perturbation.denseSubfield_adjoin_of_near`: with the same hypotheses, `k(x, z)` is dense in `F`.
* `Singularity.T4Perturbation.perturbationInClosure_holds`: the named statement `Singularity.T4Assembly.PerturbationInClosure p` holds for each `p`.

## The proof

Let `C` be the set of the limits of elements of `E = k(x, z)` in `F`. It is a field (`Singularity.valuationClosure`), and it contains `E`.

1. **The Taylor bound.** For each nonzero `f` over `K₀` and each `i ≥ 1` we have `v(f^{[i]}(t₁)) v(e)^i < v(f(t₁))` (`Singularity.T4TaylorBound.taylorBound`). So for `y ∈ F` with `0 < v(y - t₁) ≤ v(e)` the Taylor expansion of `f` at `t₁` gives `v(f(y) - f(t₁)) v(e) < v(f(t₁)) v(y - t₁)`.
2. **The estimate for `σ`.** Each `c ∈ L` is `f(t₁) / g(t₁)` with `f, g` over `K₀`. Let `c ≠ 0`, and let `σ_y(c) = f(y) / g(y)`. Then step 1 for `f` and `g` gives `v(σ_y(c) - c) v(e) < v(c) v(y - t₁)`. If `y ∈ C`, then `σ_y(c) ∈ C`, because `C` is a field that contains `K₀`.
3. **The Newton iteration.** Let `u ∈ C` and `d = u - t₁` with `0 < v(d) ≤ v(e)`. The field `L` is dense, so some `c ∈ L` has `v(d - c) v(e) < v(d)^2`. Then `v(c) = v(d)`, and `u' = u - σ_u(c)` lies in `C` with `v(u' - t₁) v(e) < v(d)^2`. Start with `u = z`, and let `q = (z - t₁) / e`, so `v(q) < 1`. After `n` steps, `v(u - t₁) ≤ v(e) v(q)^{2^n}`. The value group is archimedean, so `t₁ ∈ C`.
4. **Density.** The field `C` contains `t₁` and `x`, so it contains `L`. The field `L` is dense in `F`, so `E` is dense in `F`.

## Comparison with the handbook

The handbook (Lemma 3.57.4) perturbs all the coordinates of an analytically bounded system and uses the homomorphism `σ_w` of Lemma 3.52.5 on the completion. Here only `t₁` moves, and the map `σ_u` is used only on the elements of `L`. So the proof needs only the bound of step 1 at `t₁`, and no completion: the closure of `E` inside `F` is enough, because `L` is dense in `F`.

The hypothesis on `z` is stated with an element `e`. The handbook writes `ν(z - t₁) > λ`. The supremum `λ` is not attained (Lemma 3.57.3, part 2), so a condition `ν(z - t₁) > ν(t₁ - a)` for each `a ∈ K₀` gives only `ν(z - t₁) ≥ λ`. The element `e` with `ν(z - t₁) > ν(e) ≥ λ` gives the strict inequality. If `ν(z - t₁) > λ`, then such an `e` exists in a field whose value group is dense in `ℝ`, for example `e = (z - t₁) / x^n` for a suitable monomial when `m ≥ 2`. The file does not prove this.

## What is not proved

* The file does not prove the algebraic independence of `(z, x)` over `k` (Lemma 3.57.4, first claim).
* The file does not prove the named statements `CompletionPrinciple` and `RationalFieldM` of `Singularity.T4Assembly`. The file `Singularity.Valuation.T4CompletionPrinciple` proves `CompletionPrinciple`, and `Singularity.T4Final.rationalFieldM_holds` proves `RationalFieldM`. `Singularity/Valuation/T4Final.lean` proves Target T4 with no hypothesis.

## References

* The handbook, Volume 9, Section 3.57 (Lemma 3.57.3, Lemma 3.57.4 and Theorem 3.57.5, Steps 4 and 5) and Section 3.52 (Lemma 3.52.5 and Theorem 3.52.6).
-/

open Finset Polynomial IntermediateField

universe u

namespace Singularity

namespace T4Perturbation

/-! ### Two estimates -/

section Estimates

variable {F Γ₀ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀)

/-- **The Taylor estimate.** Let `f` be a polynomial over `K` with `f(t) ≠ 0`, and let `v(f^{[i]}(t)) v(e)^i < v(f(t))` for each `i ≥ 1`. Let `y ≠ t` with `v(y - t) ≤ v(e)`. Then `v(f(y) - f(t)) v(e) < v(f(t)) v(y - t)`. Each term `f^{[i]}(t) (y - t)^i` of the Taylor expansion has this bound, because `v(y - t)^i v(e) ≤ v(e)^i v(y - t)`. -/
theorem valuation_aeval_sub_aeval_mul_lt {K : Type*} [Field K] [Algebra K F] (f : K[X])
    {t e y : F} (hf : aeval t f ≠ 0)
    (htay : ∀ i, 1 ≤ i → v (aeval t (hasseDeriv i f)) * v e ^ i < v (aeval t f))
    (hy : y - t ≠ 0) (hye : v (y - t) ≤ v e) :
    v (aeval y f - aeval t f) * v e < v (aeval t f) * v (y - t) := by
  have hf0 : v (aeval t f) ≠ 0 := (Valuation.ne_zero_iff v).2 hf
  have hd0 : v (y - t) ≠ 0 := (Valuation.ne_zero_iff v).2 hy
  have h := eval_sub_eval_eq_sum_hasseDeriv (f.map (algebraMap K F)) le_rfl t y
  rw [eval_map_algebraMap, eval_map_algebraMap] at h
  rw [h, ← map_mul, Finset.sum_mul]
  refine v.map_sum_lt (mul_ne_zero hf0 hd0) fun i hi => ?_
  have hi1 := (mem_Icc.1 hi).1
  rw [hasseDeriv_map, eval_map_algebraMap, map_mul, map_mul, map_pow]
  have key : v (y - t) ^ i * v e ≤ v e ^ i * v (y - t) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi1
    calc v (y - t) ^ (j + 1) * v e = v (y - t) ^ j * (v (y - t) * v e) := by
          rw [pow_succ, mul_assoc]
      _ ≤ v e ^ j * (v (y - t) * v e) := mul_le_mul_left (pow_le_pow_left' hye j) _
      _ = v e ^ (j + 1) * v (y - t) := by
          rw [mul_comm (v (y - t)) (v e), ← mul_assoc, ← pow_succ]
  calc v (aeval t (hasseDeriv i f)) * v (y - t) ^ i * v e
        = v (aeval t (hasseDeriv i f)) * (v (y - t) ^ i * v e) := mul_assoc _ _ _
    _ ≤ v (aeval t (hasseDeriv i f)) * (v e ^ i * v (y - t)) := mul_le_mul_right key _
    _ = v (aeval t (hasseDeriv i f)) * v e ^ i * v (y - t) := (mul_assoc _ _ _).symm
    _ < v (aeval t f) * v (y - t) := mul_lt_mul_of_pos_right (htay i hi1) (zero_lt_iff.2 hd0)

/-- **The estimate for a quotient.** Let `F₁, G₁ ≠ 0`, let `δ ≤ ε`, and let `v(A - F₁) ε < v(F₁) δ` and `v(B - G₁) ε < v(G₁) δ`. Then `v(A / B - F₁ / G₁) ε < v(F₁ / G₁) δ`. With `c = F₁ / G₁` we have `A - c B = (A - F₁) - c (B - G₁)` and `v(B) = v(G₁)`. -/
theorem valuation_div_sub_div_mul_lt {A B F₁ G₁ : F} {δ ε : Γ₀} (hF : F₁ ≠ 0) (hG : G₁ ≠ 0)
    (hA : v (A - F₁) * ε < v F₁ * δ) (hB : v (B - G₁) * ε < v G₁ * δ) (hδε : δ ≤ ε) :
    v (A / B - F₁ / G₁) * ε < v (F₁ / G₁) * δ := by
  have hG0 : v G₁ ≠ 0 := (Valuation.ne_zero_iff v).2 hG
  have hBG : v (B - G₁) < v G₁ :=
    lt_of_mul_lt_mul_right' (hB.trans_le (mul_le_mul_right hδε _))
  have hvB : v B = v G₁ := Valuation.map_eq_of_sub_lt v hBG
  have hB0 : B ≠ 0 := fun h => hG0 (by rw [← hvB, h, map_zero])
  obtain ⟨c, hc⟩ : ∃ c, c = F₁ / G₁ := ⟨_, rfl⟩
  rw [← hc]
  have hvc : v c ≠ 0 := (Valuation.ne_zero_iff v).2 (hc ▸ div_ne_zero hF hG)
  have hcG : F₁ = c * G₁ := by rw [hc, div_mul_cancel₀ F₁ hG]
  have h1 : v (A - F₁) * ε < v c * v G₁ * δ := by rwa [← map_mul, ← hcG]
  have h2 : v (c * (B - G₁)) * ε < v c * v G₁ * δ := by
    rw [map_mul]
    simp only [mul_assoc]
    exact mul_lt_mul_of_pos_left hB (zero_lt_iff.2 hvc)
  have h3 : v (A - c * B) * ε < v c * v G₁ * δ := by
    have heq : A - c * B = (A - F₁) - c * (B - G₁) := by rw [hcG]; ring
    rw [heq]
    calc v ((A - F₁) - c * (B - G₁)) * ε ≤ max (v (A - F₁)) (v (c * (B - G₁))) * ε :=
          mul_le_mul_left (v.map_sub _ _) _
      _ < v c * v G₁ * δ := by
          rcases max_choice (v (A - F₁)) (v (c * (B - G₁))) with h | h <;> rw [h]
          · exact h1
          · exact h2
  have hdiv : A / B - c = (A - c * B) * B⁻¹ := by
    rw [sub_mul, mul_assoc, mul_inv_cancel₀ hB0, mul_one, div_eq_mul_inv]
  rw [hdiv, map_mul, map_inv₀, hvB, mul_right_comm, mul_inv_lt_iff₀ (zero_lt_iff.2 hG0)]
  calc v (A - c * B) * ε < v c * v G₁ * δ := h3
    _ = v c * δ * v G₁ := mul_right_comm _ _ _

end Estimates

/-! ### The closure of a subfield over `k` -/

section Closure

variable {k F : Type*} [Field k] [Field F] [Algebra k F] (V : ValuationSubring F)

/-- An element `z` lies in the closure of `E` (`Singularity.valuationClosure`, seen as a field over `k`) if and only if for each `y ≠ 0` some `c ∈ E` has `v(z - c) < v(y)`. -/
theorem mem_closure_iff (E : IntermediateField k F) {z : F} :
    z ∈ (valuationClosure E V).restrictScalars k ↔
      ∀ y : F, y ≠ 0 → ∃ c ∈ E, V.valuation (z - c) < V.valuation y := by
  rw [IntermediateField.mem_restrictScalars, mem_valuationClosure]
  constructor
  · intro h y hy
    obtain ⟨c, hc⟩ := h y hy
    exact ⟨c, c.2, hc⟩
  · intro h y hy
    obtain ⟨c, hc, hlt⟩ := h y hy
    exact ⟨⟨c, hc⟩, hlt⟩

/-- The field `E` lies in its closure. -/
theorem le_closure (E : IntermediateField k F) : E ≤ (valuationClosure E V).restrictScalars k :=
  fun c hc => (valuationClosure E V).algebraMap_mem ⟨c, hc⟩

/-- Let `L` be dense in `F`, and let `L` lie in the closure of `E`. Then `E` is dense in `F`. -/
theorem denseSubfield_of_le_closure {E L : IntermediateField k F}
    (hL : DenseSubfield V.valuation L.toSubfield)
    (hLE : L ≤ (valuationClosure E V).restrictScalars k) :
    DenseSubfield V.valuation E.toSubfield := by
  intro w y hy
  obtain ⟨c, hc, hwc⟩ := hL w y hy
  obtain ⟨c', hc', hcc'⟩ := (mem_closure_iff V E).1 (hLE hc) y hy
  refine ⟨c', hc', ?_⟩
  have h : w - c' = (w - c) + (c - c') := by ring
  rw [h]
  exact V.valuation.map_add_lt hwc hcc'

/-- Let `K ≤ S`, let `f` be a polynomial over `K`, and let `u ∈ S`. Then `f(u) ∈ S`. -/
theorem aeval_mem {K S : IntermediateField k F} (hKS : K ≤ S) (f : K[X]) {u : F} (hu : u ∈ S) :
    aeval u f ∈ S := by
  rw [aeval_eq_sum_range]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  exact mul_mem (hKS (f.coeff i).2) (pow_mem hu i)

end Closure

/-! ### The dense case and the perturbation -/

section Field

variable {k F : Type*} [Field k] [Field F] [Algebra k F] (V : ValuationSubring F) {m : ℕ}

/-- **The dense case** (Volume 9, Theorem 3.57.5, Step 4 of the handbook). If the distance of `t₁` from `K₀ = k(x)` is infinite, that is, `t₁` is a limit of elements of `K₀`, then `K₀` is dense in `F`. The closure of `K₀` contains `t₁` and `x`, so it contains `L = k(x, t₁)`, and `L` is dense in `F`. -/
theorem denseSubfield_monomial_of_infinite_distance {x : Fin m → F} {t₁ : F}
    (hd : IsCompleteOverFirstLevel k V x t₁)
    (hinf : ¬HasFiniteDistance V (adjoin k (Set.range x)) t₁) :
    DenseSubfield V.valuation (adjoin k (Set.range x)).toSubfield := by
  refine denseSubfield_of_le_closure V hd.2.2 ?_
  rw [adjoin_le_iff]
  rintro s (rfl | ⟨i, rfl⟩)
  · refine (mem_closure_iff V _).2 fun y hy => ?_
    by_contra h
    simp only [not_exists, not_and, not_lt] at h
    exact hinf ⟨y, hy, h⟩
  · exact le_closure V _ (subset_adjoin k _ ⟨i, rfl⟩)

/-- Each element of `k(S, t)` is `r(t) / s(t)` for two polynomials `r` and `s` over `k(S)`. -/
theorem exists_eq_div_of_mem_adjoin_insert {S : Set F} {t c : F}
    (hc : c ∈ adjoin k (insert t S)) : ∃ r s : (adjoin k S)[X], c = aeval t r / aeval t s := by
  rw [Set.insert_eq, Set.union_comm, ← adjoin_adjoin_left, mem_restrictScalars] at hc
  exact (mem_adjoin_simple_iff _ _).1 hc

/-- **The estimate for `σ`.** Let `K₀ ≤ C`, and let the Taylor bound hold at `t₁` with the element `e`. Let `c = r(t₁) / s(t₁) ≠ 0` with `r, s` over `K₀`. Let `u ∈ C` with `u ≠ t₁` and `v(u - t₁) ≤ v(e)`. Then `σ_u(c) = r(u) / s(u)` lies in `C`, and `v(σ_u(c) - c) v(e) < v(c) v(u - t₁)`. -/
theorem exists_mem_valuation_sub_mul_lt {K₀ C : IntermediateField k F} (hKC : K₀ ≤ C)
    {t₁ e u c : F}
    (htay : ∀ f : K₀[X], f ≠ 0 → ∀ i, 1 ≤ i →
      V.valuation (aeval t₁ (hasseDeriv i f)) * V.valuation e ^ i < V.valuation (aeval t₁ f))
    (hu : u ∈ C) (hd : u - t₁ ≠ 0) (hde : V.valuation (u - t₁) ≤ V.valuation e) {r s : K₀[X]}
    (hrs : c = aeval t₁ r / aeval t₁ s) (hc : c ≠ 0) :
    ∃ c' ∈ C, V.valuation (c' - c) * V.valuation e < V.valuation c * V.valuation (u - t₁) := by
  rw [hrs] at hc ⊢
  obtain ⟨hr0, hs0⟩ := div_ne_zero_iff.1 hc
  have hr : r ≠ 0 := fun h => hr0 (by rw [h, map_zero])
  have hs : s ≠ 0 := fun h => hs0 (by rw [h, map_zero])
  have hA := valuation_aeval_sub_aeval_mul_lt V.valuation r hr0 (htay r hr) hd hde
  have hB := valuation_aeval_sub_aeval_mul_lt V.valuation s hs0 (htay s hs) hd hde
  exact ⟨aeval u r / aeval u s, div_mem (aeval_mem hKC r hu) (aeval_mem hKC s hu),
    valuation_div_sub_div_mul_lt V.valuation hr0 hs0 hA hB hde⟩

open T4TaylorBound in
/-- **The perturbation inside the closure** (Volume 9, Lemma 3.57.3 and Lemma 3.57.4 of the handbook, for a perturbation of `t₁`). Let `(x, t₁)` be the data of Target T4. Let `e ∈ F` have `v(e) ≤ v(t₁ - c)` for each `c ∈ K₀ = k(x)`, and let `z ∈ F` have `v(z - t₁) < v(e)`. In additive notation, `ν(e) ≥ λ` and `ν(z - t₁) > ν(e)`, where `λ` is the distance of `t₁` from `K₀`. Then `t₁` is a limit of elements of `k(x, z)`: for each `y ≠ 0` some `c ∈ k(x, z)` has `v(t₁ - c) < v(y)`. The proof is the Newton iteration in the closure of `k(x, z)`. -/
theorem exists_valuation_sub_lt_of_near (p : ℕ) [Fact p.Prime] [IsAlgClosed k] [CharP k p]
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1) {x : Fin m → F} {t₁ : F}
    (hd : IsCompleteOverFirstLevel k V x t₁) {e z : F}
    (he : ∀ c ∈ adjoin k (Set.range x), V.valuation e ≤ V.valuation (t₁ - c))
    (hz : V.valuation (z - t₁) < V.valuation e) :
    ∀ y : F, y ≠ 0 → ∃ c ∈ adjoin k (insert z (Set.range x)), V.valuation (t₁ - c) < V.valuation y := by
  classical
  set K₀ := adjoin k (Set.range x) with hK₀
  set E := adjoin k (insert z (Set.range x)) with hE
  set C := (valuationClosure E V).restrictScalars k with hC
  have hve : V.valuation e ≠ 0 := (zero_le.trans_lt hz).ne'
  have he0 : e ≠ 0 := (V.valuation.ne_zero_iff).1 hve
  have hve0 : 0 < V.valuation e := zero_lt_iff.2 hve
  -- The Taylor bound at `t₁`.
  have hnb : ∀ a ∈ K₀, ∃ a' ∈ K₀, V.valuation (t₁ - a') < V.valuation (t₁ - a) := by
    intro a ha
    have hne : t₁ - a ≠ 0 := by
      intro h0
      have h := he a ha
      rw [h0, map_zero] at h
      exact hve (le_antisymm h zero_le)
    exact exists_valuation_sub_lt_of_isImmediateOver V hd.2.1 ha hne
  obtain ⟨-, htay⟩ := taylorBound V p hk hV hd.1 hnb he0 he
  have hEC : E ≤ C := le_closure V E
  have hKC : K₀ ≤ C := (adjoin.mono k _ _ (Set.subset_insert _ _)).trans hEC
  -- The Newton step.
  have hstep : ∀ u ∈ C, V.valuation (u - t₁) ≤ V.valuation e →
      ∃ u' ∈ C, V.valuation (u' - t₁) * V.valuation e ≤ V.valuation (u - t₁) ^ 2 := by
    intro u hu hue
    by_cases hd0 : u - t₁ = 0
    · exact ⟨u, hu, by rw [hd0, map_zero, zero_mul]; exact zero_le⟩
    have hvd : V.valuation (u - t₁) ≠ 0 := (V.valuation.ne_zero_iff).2 hd0
    obtain ⟨c, hcL, hdc⟩ := hd.2.2 (u - t₁) ((u - t₁) ^ 2 / e)
      (div_ne_zero (pow_ne_zero 2 hd0) he0)
    have h1 : V.valuation ((u - t₁) ^ 2 / e) * V.valuation e = V.valuation (u - t₁) ^ 2 := by
      rw [← map_mul, div_mul_cancel₀ _ he0, map_pow]
    have hdc' : V.valuation (u - t₁ - c) * V.valuation e < V.valuation (u - t₁) ^ 2 := by
      rw [← h1]
      exact mul_lt_mul_of_pos_right hdc hve0
    have hdlt : V.valuation (u - t₁ - c) < V.valuation (u - t₁) := by
      have h2 : V.valuation (u - t₁) ^ 2 ≤ V.valuation (u - t₁) * V.valuation e := by
        rw [pow_two]
        exact mul_le_mul_right hue _
      exact lt_of_mul_lt_mul_right' (hdc'.trans_le h2)
    have hvc : V.valuation c = V.valuation (u - t₁) := by
      apply Valuation.map_eq_of_sub_lt
      rwa [Valuation.map_sub_swap]
    have hc0 : c ≠ 0 := fun h => hvd (by rw [← hvc, h, map_zero])
    obtain ⟨r, s, hrs⟩ := exists_eq_div_of_mem_adjoin_insert hcL
    obtain ⟨c', hc'C, hc'⟩ := exists_mem_valuation_sub_mul_lt V hKC htay hu hd0 hue hrs hc0
    rw [hvc, ← pow_two] at hc'
    refine ⟨u - c', sub_mem hu hc'C, ?_⟩
    have heq : u - c' - t₁ = (u - t₁ - c) - (c' - c) := by ring
    rw [heq]
    refine le_of_lt ?_
    calc V.valuation ((u - t₁ - c) - (c' - c)) * V.valuation e
        ≤ max (V.valuation (u - t₁ - c)) (V.valuation (c' - c)) * V.valuation e :=
          mul_le_mul_left (V.valuation.map_sub _ _) _
      _ < V.valuation (u - t₁) ^ 2 := by
          rcases max_choice (V.valuation (u - t₁ - c)) (V.valuation (c' - c)) with h | h <;>
            rw [h]
          · exact hdc'
          · exact hc'
  -- The iteration.
  obtain ⟨q, hqe⟩ : ∃ q, q * e = z - t₁ := ⟨(z - t₁) / e, div_mul_cancel₀ _ he0⟩
  have hq : V.valuation q < 1 := by
    refine lt_of_mul_lt_mul_right' (a := V.valuation e) ?_
    rw [← map_mul, hqe, one_mul]
    exact hz
  have hiter : ∀ n : ℕ, ∃ u ∈ C, V.valuation (u - t₁) ≤ V.valuation q ^ 2 ^ n * V.valuation e := by
    intro n
    induction n with
    | zero =>
      refine ⟨z, hEC (subset_adjoin k _ (Set.mem_insert z _)), ?_⟩
      rw [pow_zero, pow_one, ← map_mul, hqe]
    | succ n ih =>
      obtain ⟨u, hu, hle⟩ := ih
      have hue : V.valuation (u - t₁) ≤ V.valuation e :=
        hle.trans ((mul_le_mul_left (pow_le_one' hq.le _) _).trans_eq (one_mul _))
      obtain ⟨u', hu', hu'le⟩ := hstep u hu hue
      refine ⟨u', hu', ?_⟩
      rw [pow_succ, pow_mul]
      refine le_of_mul_le_mul_right ?_ hve0
      calc V.valuation (u' - t₁) * V.valuation e ≤ V.valuation (u - t₁) ^ 2 := hu'le
        _ ≤ (V.valuation q ^ 2 ^ n * V.valuation e) ^ 2 := pow_le_pow_left' hle 2
        _ = (V.valuation q ^ 2 ^ n) ^ 2 * V.valuation e * V.valuation e := by
          rw [mul_pow, pow_two (V.valuation e), mul_assoc]
  -- The element `t₁` is a limit of elements of `E`.
  intro y hy
  obtain ⟨N, hN⟩ := exists_valuation_pow_lt_of_ringKrullDim_eq_one V hV hq (div_ne_zero hy he0)
  obtain ⟨u, hu, hle⟩ := hiter N
  obtain ⟨c, hc, huc⟩ := (mem_closure_iff V E).1 hu y hy
  refine ⟨c, hc, ?_⟩
  have h1 : V.valuation (u - t₁) < V.valuation y :=
    calc V.valuation (u - t₁) ≤ V.valuation q ^ 2 ^ N * V.valuation e := hle
      _ ≤ V.valuation q ^ N * V.valuation e :=
        mul_le_mul_left (pow_le_pow_right_of_le_one' hq.le (Nat.lt_two_pow_self (n := N)).le) _
      _ < V.valuation (y / e) * V.valuation e := mul_lt_mul_of_pos_right hN hve0
      _ = V.valuation y := by rw [← map_mul, div_mul_cancel₀ _ he0]
  have h : t₁ - c = (u - c) - (u - t₁) := by ring
  rw [h]
  exact V.valuation.map_sub_lt huc h1

/-- **The perturbation inside the completion** (Volume 9, Lemma 3.57.4 of the handbook, for a perturbation of `t₁`, as in Theorem 3.57.5, Step 5). Let `(x, t₁)` be the data of Target T4. Let `e ∈ F` have `v(e) ≤ v(t₁ - c)` for each `c ∈ K₀ = k(x)`, and let `z ∈ F` have `v(z - t₁) < v(e)`. Then `k(x, z)` is dense in `F`. The closure of `k(x, z)` contains `t₁` (`exists_valuation_sub_lt_of_near`) and `x`, so it contains `L = k(x, t₁)`, and `L` is dense in `F`. -/
theorem denseSubfield_adjoin_of_near (p : ℕ) [Fact p.Prime] [IsAlgClosed k] [CharP k p]
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1) {x : Fin m → F} {t₁ : F}
    (hd : IsCompleteOverFirstLevel k V x t₁) {e z : F}
    (he : ∀ c ∈ adjoin k (Set.range x), V.valuation e ≤ V.valuation (t₁ - c))
    (hz : V.valuation (z - t₁) < V.valuation e) :
    DenseSubfield V.valuation (adjoin k (insert z (Set.range x))).toSubfield := by
  refine denseSubfield_of_le_closure V hd.2.2 ?_
  rw [adjoin_le_iff]
  rintro s (rfl | ⟨i, rfl⟩)
  · exact (mem_closure_iff V _).2 (exists_valuation_sub_lt_of_near V p hk hV hd he hz)
  · exact le_closure V _ (subset_adjoin k _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩))

end Field

/-! ### The named statement of the assembly -/

/-- **The named statement `PerturbationInClosure` holds** (Volume 9, Lemma 3.57.3 and Lemma 3.57.4 of the handbook). This is `exists_valuation_sub_lt_of_near` with `e = y₀`. The hypothesis that `F` is a function field is not used. -/
theorem perturbationInClosure_holds (p : ℕ) : T4Assembly.PerturbationInClosure.{u} p := by
  intro hp k F _ _ _ _ _ _ V hk hV m x t₁ hd y₀ _ he z hz
  have := Fact.mk hp
  exact exists_valuation_sub_lt_of_near V p hk hV hd he hz

end T4Perturbation

end Singularity
