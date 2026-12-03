/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Topology.Algebra.Valued.ValuationTopology
import Singularity.Valuation.T1PBasisExists

/-!
# A primitive element by approximation

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box B4 of the proof tree. It proves the stabilizer lemma of Volume 9, Section 7.3 of the handbook (Lemma 7.3.1, which is Lemma 6.6.1) and part 1 of Theorem 7.3.4 (Theorem 6.6.3), the step on `p`-bases.

The valuations take values in `ℝ≥0`, as in `Singularity/Valuation/T3CompletionDegree.lean`. In this multiplicative notation the condition `ν(y) > γ` of the handbook becomes `v y < r` for a real `r > 0`, and a valuation that is trivial on `k` takes the value `1` on each nonzero element of `k`.

## Main definitions

* `Singularity.T3PrimitiveElement.OrbitContinuous v G y`: the orbit map `σ ↦ σ • y` of `G` is continuous at each point for the topology of `v`. The proof of Lemma 7.3.1 uses the continuity of the action only in this form.
* `Singularity.T3PrimitiveElement.shift t a f`: the polynomial `f(T + t, Y + a)`.

## Main results

* `Singularity.T3PrimitiveElement.exists_valuation_sub_le`: Step 2 of the proof of Lemma 7.3.1, the Taylor bound. There are `c` and `M` such that `v (λ c₀₁ - c) ≤ M v(ε)` whenever `f(t + ε, a - λ ε) = 0`, `v(ε) ≤ 1`, `v(λ) ≤ 1` and `ε ≠ 0`. Here `c₀₁ = ∂f/∂Y (t, a)`.
* `Singularity.T3PrimitiveElement.finite_stabilizer_ne`: Lemma 7.3.1 (Lemma 6.6.1), the stabilizer lemma. Only finitely many `λ ∈ k` have `Stab(a + λ t) ≠ Stab(t) ∩ Stab(a)`.
* `Singularity.T3PrimitiveElement.exists_stabilizer_eq`: for an infinite field `k` some `λ ∈ k` has `Stab(a + λ t) = Stab(t) ∩ Stab(a)`.
* `Singularity.T3PrimitiveElement.finite_stabilizer_ne_of_continuousSMul`: Lemma 7.3.1 for a valued field `L` of rank one and a compact group `G` with a continuous action map `G × L → L`, as the handbook states it.
* `Singularity.T3PrimitiveElement.subsingleton_mem_adjoin`: part 1 of the proof of Theorem 7.3.4 (Theorem 6.6.3). If `(x, t)` is a `p`-basis, then at most one `λ ∈ k` has `a + λ t ∈ F^p(x)`.
* `Singularity.T3PrimitiveElement.isPBasis_insert`: part 1 of Theorem 7.3.4. If `a + λ t ∉ F^p(x)`, then `(x, a + λ t)` is a `p`-basis.
* `Singularity.T3PrimitiveElement.isSeparable_adjoin_insert`: part 1 of Theorem 7.3.4, the separability. For a finitely generated field `F`, the field `F` is separable algebraic over `k(x, a + λ t)`.

## The proof

The stabilizer lemma follows the proof of the handbook with one change in Step 1. For `σ ∈ G` put `ε_σ = σ t - t` and `η_σ = σ a - a`. A witness `σ` for a bad `λ` has `ε_σ ≠ 0` and `η_σ = -λ ε_σ`. The Taylor expansion of `f` at `(t, a)` gives `δ > 0` such that at most one `λ` has a witness with `v(ε_σ) < δ` (Steps 2 and 3). For the other witnesses the handbook uses the compact set `G_N` and the continuous map `φ`. Here we cover `G` by finitely many open sets `W_σ`, on which `τ t` is near `σ t` and `τ a` is near `σ a`. If `τ ∈ W_σ` is a witness for `λ` with `v(ε_τ) ≥ δ`, then `v(λ ε_σ + η_σ) < v(ε_σ)`, and at most one `λ ∈ k` has this property. So the bad values lie in a finite union of sets with at most one element.

Part 1 of Theorem 7.3.4 is linear algebra over `L = k F^p`. The element `t` is not in `L(x)`, since `(x, t)` is `p`-independent. If `a + λ t` and `a + λ' t` are both in `L(x)` with `λ ≠ λ'`, then `t ∈ L(x)`. For the other `λ`, the degree `[L(x, a + λ t) : L]` is `p [L(x) : L] = [F : L]`, so `L(x, a + λ t) = F`.

## The scope

* The file proves Lemma 7.3.1 (Lemma 6.6.1) in full, and part 1 of Theorem 7.3.4 (Theorem 6.6.3) in an abstract form: `x` is a finite set `B`, and `F^p(x)` is `L(B)` with `L = k F^p`. For a perfect field `k` this is `F^p(x)`.
* Lemma 7.3.3 on the action of `G = Aut(K̃|K^h)` on `C_x`, and parts 2 and 3 of Theorem 7.3.4 are not proved. They need the field `C_x`, the Krull topology on `G` and the quoted facts (F1), (F2) and (F6).
* Lemma 7.3.6, Proposition 7.3.7, Lemmas 7.3.9 and 7.3.10, Theorem 7.3.12 and Corollary 7.3.13 (Theorem 6.6.7) are not proved here.
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it, and it does not prove a part of a proof of it.

## References

* The handbook, Volume 9, Section 7.3: Lemma 7.3.1 (Lemma 6.6.1) and Theorem 7.3.4, part 1 (Theorem 6.6.3, part 1).
* The handbook, Volume 9, Section 6.6: Lemma 6.6.1 and Theorem 6.6.3.
* The handbook, Volume 9, Lemma 3.55.5, part 2, and Lemma 7.2.2, part 3.
-/

open scoped NNReal Topology Polynomial

open Polynomial Filter

namespace Singularity

namespace T3PrimitiveElement

/-! ### Bounds for the values of a polynomial -/

section Bounds

variable {L : Type*} [Field L] (v : Valuation L ℝ≥0)

/-- **A bound on the unit ball.** A polynomial `q` over `L` has bounded values on the set of `e` with `v e ≤ 1`. -/
theorem exists_bound_eval (q : L[X]) : ∃ M : ℝ≥0, ∀ e : L, v e ≤ 1 → v (q.eval e) ≤ M := by
  refine ⟨∑ i ∈ q.support, v (q.coeff i), fun e he => ?_⟩
  rw [eval_eq_sum, Polynomial.sum_def]
  refine v.map_sum_le fun i hi => ?_
  rw [map_mul, map_pow]
  calc v (q.coeff i) * v e ^ i ≤ v (q.coeff i) :=
        mul_le_of_le_one_right (zero_le _) (pow_le_one₀ (zero_le _) he)
    _ ≤ _ := Finset.single_le_sum (fun j _ => zero_le (v (q.coeff j))) hi

/-- **A bound on the unit ball in two variables.** A polynomial `Q(T, Y)` over `L` has bounded values `Q(e, z)` on the set of `(e, z)` with `v e ≤ 1` and `v z ≤ 1`. -/
theorem exists_bound_evalEval (Q : L[X][X]) :
    ∃ M : ℝ≥0, ∀ e z : L, v e ≤ 1 → v z ≤ 1 → v (Q.evalEval e z) ≤ M := by
  choose M hM using fun i => exists_bound_eval v (Q.coeff i)
  refine ⟨∑ i ∈ Q.support, M i, fun e z he hz => ?_⟩
  rw [evalEval, eval_eq_sum, Polynomial.sum_def, eval_finset_sum]
  refine v.map_sum_le fun i hi => ?_
  rw [eval_mul, eval_pow, eval_C, map_mul, map_pow]
  calc v ((Q.coeff i).eval e) * v z ^ i ≤ v ((Q.coeff i).eval e) :=
        mul_le_of_le_one_right (zero_le _) (pow_le_one₀ (zero_le _) hz)
    _ ≤ M i := hM i e he
    _ ≤ _ := Finset.single_le_sum (fun j _ => zero_le (M j)) hi

end Bounds

/-! ### The Taylor expansion at a point -/

section Taylor

variable {L : Type*} [Field L]

/-- **The shift of a polynomial in two variables.** For `f(T, Y)` this is `f(T + t, Y + a)`. The inner variable is `T`, and the outer variable is `Y`, as in `Polynomial.evalEval`. -/
noncomputable def shift (t a : L) (f : L[X][X]) : L[X][X] :=
  (f.map (compRingHom (X + C t))).comp (X + C (C a))

/-- The value of the shift at `(e, z)` is the value of `f` at `(e + t, z + a)`. -/
theorem evalEval_shift (t a e z : L) (f : L[X][X]) :
    (shift t a f).evalEval e z = f.evalEval (e + t) (z + a) := by
  have h : (C z + C a : L[X]) = compRingHom (X + C t) (C (z + a)) := by
    rw [coe_compRingHom_apply, C_comp, C_add]
  simp only [shift, evalEval]
  rw [eval_comp, eval_add, eval_X, eval_C, eval_map, h, eval₂_at_apply, coe_compRingHom_apply,
    eval_comp, eval_add, eval_X, eval_C]

/-- The derivative in `Y` commutes with the shift. -/
theorem derivative_shift (t a : L) (f : L[X][X]) :
    derivative (shift t a f) = shift t a (derivative f) := by
  simp [shift, derivative_comp, derivative_map]

variable (v : Valuation L ℝ≥0)

/-- **The Taylor bound** (Volume 9, Lemma 7.3.1, Step 2 of the proof, which is Lemma 6.6.1, of the handbook). Let `f(t, a) = 0`, and put `c₀₁ = ∂f/∂Y (t, a)`. Then there are `c` and `M` with this property. If `ε ≠ 0`, `v ε ≤ 1`, `v λ ≤ 1` and `f(t + ε, a - λ ε) = 0`, then `v (λ c₀₁ - c) ≤ M v ε`. Here `c` is `c₁₀ = ∂f/∂T (t, a)`. -/
theorem exists_valuation_sub_le (t a : L) (f : L[X][X]) (hf0 : f.evalEval t a = 0) :
    ∃ c : L, ∃ M : ℝ≥0, ∀ e l : L, e ≠ 0 → v e ≤ 1 → v l ≤ 1 →
      f.evalEval (e + t) (-(l * e) + a) = 0 →
        v (l * (derivative f).evalEval t a - c) ≤ M * v e := by
  set P := shift t a f with hP
  set p0 := P.coeff 0
  set p1 := P.coeff 1
  obtain ⟨R, hR⟩ : X ^ 2 ∣ P - C p0 - X * C p1 := by
    rw [X_pow_dvd_iff]
    intro d hd
    interval_cases d <;> simp [p0, p1, coeff_X_mul_zero]
  have hp0 : p0.coeff 0 = 0 := by
    have h := evalEval_shift t a 0 0 f
    rw [zero_add, zero_add, hf0, ← hP] at h
    rw [← h]
    simp [evalEval, p0, coeff_zero_eq_eval_zero]
  obtain ⟨A, hA⟩ : X ∣ p0 := X_dvd_iff.mpr hp0
  obtain ⟨A₁, hA₁⟩ : X ∣ A - C (A.coeff 0) := X_dvd_iff.mpr (by simp)
  obtain ⟨B, hB⟩ : X ∣ p1 - C (p1.coeff 0) := X_dvd_iff.mpr (by simp)
  have hc1 : p1.coeff 0 = (derivative f).evalEval t a := by
    have h := evalEval_shift t a 0 0 (derivative f)
    rw [zero_add, zero_add, ← derivative_shift, ← hP] at h
    rw [← h]
    simp [evalEval, p1, ← coeff_zero_eq_eval_zero, coeff_derivative]
  obtain ⟨M₁, hM₁⟩ := exists_bound_eval v A₁
  obtain ⟨M₂, hM₂⟩ := exists_bound_eval v B
  obtain ⟨M₃, hM₃⟩ := exists_bound_evalEval v R
  refine ⟨A.coeff 0, M₁ + M₂ + M₃, fun e l he hve hvl hroot => ?_⟩
  have hvz : v (-(l * e)) ≤ 1 := by
    rw [Valuation.map_neg, map_mul]
    exact mul_le_one' hvl hve
  have E1 := congrArg (evalEval e (-(l * e))) hR
  simp only [evalEval_sub, evalEval_mul, evalEval_C, evalEval_X, evalEval_pow] at E1
  rw [hP, evalEval_shift, hroot] at E1
  have E2 := congrArg (eval e) hA
  have E3 := congrArg (eval e) hA₁
  have E4 := congrArg (eval e) hB
  simp only [eval_mul, eval_X, eval_sub, eval_C] at E2 E3 E4
  rw [hc1] at E4
  have key : l * (derivative f).evalEval t a - A.coeff 0 =
      e * (A₁.eval e - l * B.eval e + l ^ 2 * R.evalEval e (-(l * e))) := by
    apply mul_left_cancel₀ he
    linear_combination E1 + E2 + e * E3 + (-(l * e)) * E4
  rw [key, map_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (zero_le _)
  have h1 : v (A₁.eval e) ≤ M₁ + M₂ + M₃ :=
    (hM₁ e hve).trans (le_add_right (le_add_right le_rfl))
  have h2 : v (l * B.eval e) ≤ M₁ + M₂ + M₃ := by
    rw [map_mul]
    exact (mul_le_of_le_one_left (zero_le _) hvl).trans
      ((hM₂ e hve).trans (le_add_right (le_add_left le_rfl)))
  have h3 : v (l ^ 2 * R.evalEval e (-(l * e))) ≤ M₁ + M₂ + M₃ := by
    rw [map_mul, map_pow]
    exact (mul_le_of_le_one_left (zero_le _) (pow_le_one₀ (zero_le _) hvl)).trans
      ((hM₃ e (-(l * e)) hve hvz).trans (le_add_left le_rfl))
  exact v.map_add_le (v.map_sub_le h1 h2) h3

end Taylor

/-! ### The stabilizer lemma -/

section Stabilizer

variable {L : Type*} [Field L] (v : Valuation L ℝ≥0)
variable (G : Type*) [Group G] [MulSemiringAction G L]

/-- **The orbit map is continuous.** For each `σ₀ ∈ G` and each real `γ > 0`, each `σ` near `σ₀` has `v (σ y - σ₀ y) < γ`. The proof of Lemma 7.3.1 of the handbook uses the continuity of the action only in this form. -/
def OrbitContinuous [TopologicalSpace G] (y : L) : Prop :=
  ∀ σ₀ : G, ∀ γ : ℝ≥0, 0 < γ → ∀ᶠ σ in 𝓝 σ₀, v (σ • y - σ₀ • y) < γ

variable {G}

/-- An element of `G` that fixes the coefficients of `f` maps a zero of `f` to a zero of `f`. -/
theorem evalEval_smul (K₀ : Subfield L) (σ : G) (hσ : ∀ c ∈ K₀, σ • c = c) (f : L[X][X])
    (hf : ∀ i j, (f.coeff i).coeff j ∈ K₀) (x y : L) :
    f.evalEval (σ • x) (σ • y) = σ • f.evalEval x y := by
  set ρ := MulSemiringAction.toRingHom G L σ
  have hmap : f.map (mapRingHom ρ) = f := by
    ext i j
    simp only [coeff_map, coe_mapRingHom]
    exact hσ _ (hf i j)
  have h := map_mapRingHom_evalEval (f := ρ) (p := f) x y
  rw [hmap] at h
  exact h

variable {v}

/-- Two elements `λ, λ'` of `k` with `v (λ - λ') < 1` are equal, if `v` is trivial on `k`. -/
theorem eq_of_valuation_sub_lt_one (k : Subfield L) (hk : ∀ c ∈ k, c ≠ 0 → v c = 1) {l l' : L}
    (hl : l ∈ k) (hl' : l' ∈ k) (h : v (l - l') < 1) : l = l' := by
  by_contra hne
  rw [hk _ (k.sub_mem hl hl') (sub_ne_zero.mpr hne)] at h
  exact lt_irrefl _ h

/-- At most one `λ ∈ k` has `v (λ c - y) < v c`, if `v` is trivial on `k`. -/
theorem eq_of_valuation_mul_sub_lt (k : Subfield L) (hk : ∀ c ∈ k, c ≠ 0 → v c = 1)
    {l l' c y : L} (hl : l ∈ k) (hl' : l' ∈ k) (h : v (l * c - y) < v c)
    (h' : v (l' * c - y) < v c) : l = l' := by
  apply eq_of_valuation_sub_lt_one k hk hl hl'
  have h2 : v ((l - l') * c) < v c := by
    have e : (l - l') * c = (l * c - y) - (l' * c - y) := by ring
    rw [e]
    exact v.map_sub_lt h h'
  rw [map_mul] at h2
  exact lt_of_mul_lt_mul_right (by rwa [one_mul]) (zero_le (v c))

/-- If `v` is trivial on `k`, then `v λ ≤ 1` for each `λ ∈ k`. -/
theorem valuation_le_one_of_mem (k : Subfield L) (hk : ∀ c ∈ k, c ≠ 0 → v c = 1) {l : L}
    (hl : l ∈ k) : v l ≤ 1 := by
  rcases eq_or_ne l 0 with rfl | h
  · simp
  · exact (hk l hl h).le

/-- **A witness** (Volume 9, Lemma 7.3.1, Step 0 of the proof, which is Lemma 6.6.1, of the handbook). If `λ ∈ k` and `Stab(a + λ t) ≠ Stab(t) ∩ Stab(a)`, then some `σ` has `σ t - t ≠ 0` and `σ a - a = -λ (σ t - t)`. -/
theorem exists_witness (k : Subfield L) (hk : ∀ σ : G, ∀ c ∈ k, σ • c = c) {t a l : L}
    (hl : l ∈ k)
    (hne : MulAction.stabilizer G (a + l * t) ≠
      MulAction.stabilizer G t ⊓ MulAction.stabilizer G a) :
    ∃ σ : G, σ • t - t ≠ 0 ∧ σ • a - a = -(l * (σ • t - t)) := by
  have hfix : ∀ σ : G, σ • (a + l * t) = σ • a + l * σ • t := fun σ => by
    rw [smul_add, smul_mul', hk σ l hl]
  have hle : MulAction.stabilizer G t ⊓ MulAction.stabilizer G a ≤
      MulAction.stabilizer G (a + l * t) := by
    intro σ hσ
    rw [Subgroup.mem_inf, MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff] at hσ
    rw [MulAction.mem_stabilizer_iff, hfix, hσ.1, hσ.2]
  obtain ⟨σ, hσ, hσH⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hle (Ne.symm hne))
  rw [MulAction.mem_stabilizer_iff, hfix] at hσ
  have h : σ • a - a = -(l * (σ • t - t)) := by linear_combination hσ
  refine ⟨σ, fun h0 => hσH ?_, h⟩
  rw [h0, mul_zero, neg_zero, sub_eq_zero] at h
  rw [sub_eq_zero] at h0
  exact Subgroup.mem_inf.mpr ⟨MulAction.mem_stabilizer_iff.mpr h0, MulAction.mem_stabilizer_iff.mpr h⟩

variable (v)

/-- **The witnesses that move `t` little** (Volume 9, Lemma 7.3.1, Steps 2 and 3 of the proof, which is Lemma 6.6.1, of the handbook). There is `δ` with `0 < δ ≤ 1` such that at most one `λ ∈ k` has some `ε ≠ 0` with `v ε < δ` and `f(t + ε, a - λ ε) = 0`. -/
theorem exists_subsingleton_near (k : Subfield L) (hk : ∀ c ∈ k, c ≠ 0 → v c = 1) (t a : L)
    (f : L[X][X]) (hf0 : f.evalEval t a = 0) (hf1 : (derivative f).evalEval t a ≠ 0) :
    ∃ δ : ℝ≥0, 0 < δ ∧ δ ≤ 1 ∧ {l : L | l ∈ k ∧ ∃ e : L, e ≠ 0 ∧ v e < δ ∧
      f.evalEval (e + t) (-(l * e) + a) = 0}.Subsingleton := by
  obtain ⟨c, M, hM⟩ := exists_valuation_sub_le v t a f hf0
  set c₁ := (derivative f).evalEval t a
  have hc₁ : 0 < v c₁ := (v.pos_iff).mpr hf1
  have hM1 : 0 < M + 1 := add_pos_of_nonneg_of_pos (zero_le _) one_pos
  refine ⟨min 1 (v c₁ / (M + 1)), lt_min one_pos (div_pos hc₁ hM1), min_le_left _ _, ?_⟩
  have hnear : ∀ l, l ∈ k → ∀ e : L, e ≠ 0 → v e < min 1 (v c₁ / (M + 1)) →
      f.evalEval (e + t) (-(l * e) + a) = 0 → v (l * c₁ - c) < v c₁ := by
    intro l hl e he hve hroot
    have hve1 : v e ≤ 1 := (hve.trans_le (min_le_left _ _)).le
    calc v (l * c₁ - c) ≤ M * v e := hM e l he hve1 (valuation_le_one_of_mem k hk hl) hroot
      _ ≤ (M + 1) * v e := mul_le_mul_of_nonneg_right (le_add_right le_rfl) (zero_le _)
      _ < (M + 1) * (v c₁ / (M + 1)) :=
          mul_lt_mul_of_pos_left (hve.trans_le (min_le_right _ _)) hM1
      _ = v c₁ := by field_simp
  rintro l ⟨hl, e, he, hve, hroot⟩ l' ⟨hl', e', he', hve', hroot'⟩
  exact eq_of_valuation_mul_sub_lt k hk hl hl' (hnear l hl e he hve hroot)
    (hnear l' hl' e' he' hve' hroot')

/-- **The stabilizer lemma** (Volume 9, Lemma 7.3.1 of the handbook, which is Lemma 6.6.1). Let `G` be a compact group that acts on `L` by field automorphisms, and let the orbit maps of `t` and `a` be continuous. Let each element of `G` fix the subfield `K₀`, and let `k ⊆ K₀` be a subfield on which `v` is trivial. Let `f ∈ K₀[T, Y]` have `f(t, a) = 0` and `∂f/∂Y (t, a) ≠ 0`. Then only finitely many `λ ∈ k` have `Stab(a + λ t) ≠ Stab(t) ∩ Stab(a)`. -/
theorem finite_stabilizer_ne [TopologicalSpace G] [CompactSpace G] (K₀ k : Subfield L)
    (hkK₀ : k ≤ K₀) (hK₀ : ∀ σ : G, ∀ c ∈ K₀, σ • c = c) (hk : ∀ c ∈ k, c ≠ 0 → v c = 1)
    (t a : L) (ht : OrbitContinuous v G t) (ha : OrbitContinuous v G a) (f : L[X][X])
    (hf : ∀ i j, (f.coeff i).coeff j ∈ K₀) (hf0 : f.evalEval t a = 0)
    (hf1 : (derivative f).evalEval t a ≠ 0) :
    {l : L | l ∈ k ∧ MulAction.stabilizer G (a + l * t) ≠
      MulAction.stabilizer G t ⊓ MulAction.stabilizer G a}.Finite := by
  obtain ⟨δ, hδ, -, hnear⟩ := exists_subsingleton_near v k hk t a f hf0 hf1
  set r : G → ℝ≥0 := fun σ => max (v (σ • t - t)) δ with hr_def
  have hr : ∀ σ, 0 < r σ := fun σ => hδ.trans_le (le_max_right _ _)
  set W : G → Set G := fun σ => {τ | v (τ • t - σ • t) < r σ ∧ v (τ • a - σ • a) < r σ}
  have hW : ∀ σ ∈ (Set.univ : Set G), W σ ∈ 𝓝 σ := fun σ _ =>
    (ht σ (r σ) (hr σ)).and (ha σ (r σ) (hr σ))
  obtain ⟨T, -, hT⟩ := isCompact_univ.elim_nhds_subcover W hW
  set Ball : G → Set L := fun σ =>
    {l | l ∈ k ∧ v (l * (σ • t - t) - (a - σ • a)) < v (σ • t - t)}
  have hBall : ∀ σ, (Ball σ).Subsingleton := by
    rintro σ l ⟨hl, h⟩ l' ⟨hl', h'⟩
    exact eq_of_valuation_mul_sub_lt k hk hl hl' h h'
  refine (hnear.finite.union (T.finite_toSet.biUnion fun σ _ => (hBall σ).finite)).subset ?_
  rintro l ⟨hl, hne⟩
  obtain ⟨τ, hε, hη⟩ := exists_witness k (fun σ c hc => hK₀ σ c (hkK₀ hc)) hl hne
  have hroot : f.evalEval ((τ • t - t) + t) (-(l * (τ • t - t)) + a) = 0 := by
    rw [sub_add_cancel, ← hη, sub_add_cancel, evalEval_smul K₀ τ (hK₀ τ) f hf, hf0, smul_zero]
  by_cases hsmall : v (τ • t - t) < δ
  · exact Or.inl ⟨hl, _, hε, hsmall, hroot⟩
  · right
    push_neg at hsmall
    obtain ⟨σ, hσT, hτσ⟩ := Set.mem_iUnion₂.mp (hT (Set.mem_univ τ))
    refine Set.mem_iUnion₂.mpr ⟨σ, hσT, hl, ?_⟩
    obtain ⟨h1, h2⟩ := hτσ
    have hσ : δ ≤ v (σ • t - t) := by
      by_contra hlt
      push_neg at hlt
      have hrσ : r σ = δ := max_eq_right hlt.le
      have e : τ • t - t = (τ • t - σ • t) + (σ • t - t) := by ring
      have : v (τ • t - t) < δ := by
        rw [e]
        exact v.map_add_lt (hrσ ▸ h1) hlt
      exact absurd this (not_lt.mpr hsmall)
    have hrσ : r σ = v (σ • t - t) := max_eq_left hσ
    rw [hrσ] at h1 h2
    have e : l * (σ • t - t) - (a - σ • a) = -(l * (τ • t - σ • t)) - (τ • a - σ • a) := by
      linear_combination hη
    rw [e]
    refine v.map_sub_lt ?_ h2
    rw [Valuation.map_neg, map_mul]
    exact (mul_le_of_le_one_left (zero_le _) (valuation_le_one_of_mem k hk hl)).trans_lt h1

/-- **A good value of `λ`.** In the stabilizer lemma (Volume 9, Lemma 7.3.1 of the handbook, which is Lemma 6.6.1), let `k` be infinite. Then some `λ ∈ k` has `Stab(a + λ t) = Stab(t) ∩ Stab(a)`. -/
theorem exists_stabilizer_eq [TopologicalSpace G] [CompactSpace G] (K₀ k : Subfield L)
    (hkK₀ : k ≤ K₀) (hK₀ : ∀ σ : G, ∀ c ∈ K₀, σ • c = c) (hk : ∀ c ∈ k, c ≠ 0 → v c = 1)
    (hkinf : (k : Set L).Infinite) (t a : L) (ht : OrbitContinuous v G t)
    (ha : OrbitContinuous v G a) (f : L[X][X]) (hf : ∀ i j, (f.coeff i).coeff j ∈ K₀)
    (hf0 : f.evalEval t a = 0) (hf1 : (derivative f).evalEval t a ≠ 0) :
    ∃ l ∈ k, MulAction.stabilizer G (a + l * t) =
      MulAction.stabilizer G t ⊓ MulAction.stabilizer G a := by
  obtain ⟨l, hl, hl'⟩ :=
    (hkinf.diff (finite_stabilizer_ne v K₀ k hkK₀ hK₀ hk t a ht ha f hf hf0 hf1)).nonempty
  refine ⟨l, hl, ?_⟩
  by_contra h
  exact hl' ⟨hl, h⟩

/-- **A continuous action has continuous orbit maps.** Let `L` be a valued field of rank one, and let `G` act on `L` with a continuous action map `G × L → L`. Then the orbit map of each `y ∈ L` is continuous in the sense of `OrbitContinuous`. -/
theorem orbitContinuous_of_continuousSMul [Valued L ℝ≥0]
    [(Valued.v : Valuation L ℝ≥0).IsNontrivial] [TopologicalSpace G] [ContinuousSMul G L]
    (y : L) : OrbitContinuous Valued.v G y := by
  intro σ₀ γ hγ
  obtain ⟨w, hw0, hw1⟩ := Valuation.IsNontrivial.exists_lt_one (v := (Valued.v : Valuation L ℝ≥0))
  obtain ⟨n, hn⟩ := NNReal.exists_pow_lt_of_lt_one hγ hw1
  have hu : (Valued.v : Valuation L ℝ≥0) (w ^ n) ≠ 0 := by
    rw [map_pow]
    exact pow_ne_zero _ ((Valued.v.ne_zero_iff).mpr hw0)
  have hball : {x : L | Valued.v (x - σ₀ • y) < γ} ∈ 𝓝 (σ₀ • y) := by
    rw [Valued.mem_nhds]
    refine ⟨Units.mk0 ((Valued.v : Valuation L ℝ≥0).restrict (w ^ n))
      ((Valuation.restrict_pos_iff (v := (Valued.v : Valuation L ℝ≥0)) _).mpr (pos_iff_ne_zero.mpr hu)).ne', ?_⟩
    intro x hx
    have hx' : Valued.v (x - σ₀ • y) < Valued.v (w ^ n) :=
      Valuation.restrict_lt_iff.mp (by simpa only [Set.mem_setOf_eq, Units.val_mk0] using hx)
    rw [map_pow] at hx'
    exact hx'.trans hn
  exact ((continuous_id.smul continuous_const).tendsto σ₀).eventually hball

/-- **The stabilizer lemma for a continuous action** (Volume 9, Lemma 7.3.1 of the handbook, which is Lemma 6.6.1, as stated there). Let `(L, v)` be a valued field of rank one, and let `G` be a compact group that acts on `L` by field automorphisms with a continuous action map `G × L → L`. Let each element of `G` fix the subfield `K₀`, and let `k ⊆ K₀` be a subfield on which `v` is trivial. Let `f ∈ K₀[T, Y]` have `f(t, a) = 0` and `∂f/∂Y (t, a) ≠ 0`. Then only finitely many `λ ∈ k` have `Stab(a + λ t) ≠ Stab(t) ∩ Stab(a)`. -/
theorem finite_stabilizer_ne_of_continuousSMul [Valued L ℝ≥0]
    [(Valued.v : Valuation L ℝ≥0).IsNontrivial] [TopologicalSpace G] [CompactSpace G]
    [ContinuousSMul G L] (K₀ k : Subfield L) (hkK₀ : k ≤ K₀) (hK₀ : ∀ σ : G, ∀ c ∈ K₀, σ • c = c)
    (hk : ∀ c ∈ k, c ≠ 0 → (Valued.v : Valuation L ℝ≥0) c = 1) (t a : L) (f : L[X][X])
    (hf : ∀ i j, (f.coeff i).coeff j ∈ K₀) (hf0 : f.evalEval t a = 0)
    (hf1 : (derivative f).evalEval t a ≠ 0) :
    {l : L | l ∈ k ∧ MulAction.stabilizer G (a + l * t) ≠
      MulAction.stabilizer G t ⊓ MulAction.stabilizer G a}.Finite :=
  finite_stabilizer_ne Valued.v K₀ k hkK₀ hK₀ hk t a (orbitContinuous_of_continuousSMul t)
    (orbitContinuous_of_continuousSMul a) f hf hf0 hf1

end Stabilizer

/-! ### Part 1 of Theorem 7.3.4: the `p`-basis -/

section PBasis

open Singularity.Algebra Module

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {p : ℕ} [hp : Fact p.Prime] [CharP F p]
  [DecidableEq F]

/-- If `insert t B` is a `p`-basis and `t ∉ B`, then `t ∉ L(B)` with `L = k F^p`. In the handbook, `t ∉ F^p(x)` (Volume 9, Theorem 7.3.4, proof of part 1, which is Theorem 6.6.3). -/
theorem notMem_adjoin_of_isPBasis {B : Finset F} {t : F} (htB : t ∉ B)
    (hB : IsPBasis k p (insert t B)) :
    t ∉ IntermediateField.adjoin (pSubring (K := F) k p) (B : Set F) := by
  have h := (isPIndependent_iff (k := k) (p := p) (insert t B)).mp hB.1 t (Finset.mem_insert_self t B)
  rwa [Finset.erase_insert htB] at h

/-- **At most one exceptional value** (Volume 9, Theorem 7.3.4, proof of part 1, which is Theorem 6.6.3, of the handbook). Let `insert t B` be a `p`-basis of `F` over `k`, with `t ∉ B`. Then at most one `λ ∈ k` has `a + λ t ∈ L(B)`, where `L = k F^p`. In the handbook, `B` is the family `x` and `L(B) = F^p(x)`. -/
theorem subsingleton_mem_adjoin {B : Finset F} {t : F} (htB : t ∉ B)
    (hB : IsPBasis k p (insert t B)) (a : F) :
    {l : k | a + algebraMap k F l * t ∈
      IntermediateField.adjoin (pSubring (K := F) k p) (B : Set F)}.Subsingleton := by
  intro l hl l' hl'
  by_contra hne
  apply notMem_adjoin_of_isPBasis htB hB
  set E := IntermediateField.adjoin (pSubring (K := F) k p) (B : Set F)
  have hd : algebraMap k F (l - l') * t ∈ E := by
    have : algebraMap k F (l - l') * t = (a + algebraMap k F l * t) - (a + algebraMap k F l' * t) := by
      rw [map_sub]; ring
    rw [this]
    exact E.sub_mem hl hl'
  have hc : algebraMap k F (l - l') ∈ E :=
    E.algebraMap_mem (⟨algebraMap k F (l - l'), Subring.subset_closure (Or.inl ⟨_, rfl⟩)⟩ :
      pSubring (K := F) k p)
  have hc0 : algebraMap k F (l - l') ≠ 0 :=
    (map_ne_zero (algebraMap k F)).mpr (sub_ne_zero.mpr hne)
  have : t = (algebraMap k F (l - l'))⁻¹ * (algebraMap k F (l - l') * t) := by
    rw [← mul_assoc, inv_mul_cancel₀ hc0, one_mul]
  rw [this]
  exact E.mul_mem (E.inv_mem hc) hd

/-- **The new `p`-basis** (Volume 9, Theorem 7.3.4, part 1, which is Theorem 6.6.3, part 1, of the handbook). Let `insert t B` be a `p`-basis of `F` over `k`, with `t ∉ B`. If `t' ∉ L(B)` with `L = k F^p`, then `insert t' B` is a `p`-basis of `F` over `k`. In the handbook, `t' = a + λ t` and `(x, t')` is a `p`-basis of `F`. -/
theorem isPBasis_insert {B : Finset F} {t t' : F} (htB : t ∉ B) (hB : IsPBasis k p (insert t B))
    (ht' : t' ∉ IntermediateField.adjoin (pSubring (K := F) k p) (B : Set F)) :
    IsPBasis k p (insert t' B) := by
  have ht'B : t' ∉ B := fun h => ht' (IntermediateField.subset_adjoin _ _ (Finset.mem_coe.mpr h))
  have hE : finrank (pSubring (K := F) k p)
      (IntermediateField.adjoin (pSubring (K := F) k p) (B : Set F)) = p ^ B.card := by
    have h1 := (isPIndependent_iff_finrank (k := k) (p := p) (insert t B)).mp hB.1
    rw [finrank_adjoin_insert (notMem_adjoin_of_isPBasis htB hB),
      Finset.card_insert_of_notMem htB, pow_succ'] at h1
    exact Nat.eq_of_mul_eq_mul_left hp.out.pos h1
  have hE' : finrank (pSubring (K := F) k p)
      (IntermediateField.adjoin (pSubring (K := F) k p) ((insert t' B : Finset F) : Set F)) =
        p ^ (B.card + 1) := by
    rw [finrank_adjoin_insert ht', hE, pow_succ']
  have hind : IsPIndependent k p (insert t' B) := by
    rw [isPIndependent_iff_finrank, Finset.card_insert_of_notMem ht'B]
    exact hE'
  have hF : finrank (pSubring (K := F) k p) F = p ^ (B.card + 1) := by
    rw [finrank_pSubring_eq hB, Finset.card_insert_of_notMem htB]
  have : FiniteDimensional (pSubring (K := F) k p) F :=
    Module.finite_of_finrank_pos (by rw [hF]; exact pow_pos hp.out.pos _)
  have htop : IntermediateField.adjoin (pSubring (K := F) k p) ((insert t' B : Finset F) : Set F) =
      ⊤ := by
    apply IntermediateField.eq_of_le_of_finrank_eq le_top
    rw [hE', IntermediateField.finrank_top', hF]
  refine ⟨hind, ?_⟩
  rw [span_pMonomial_eq, ← adjoin_toSubalgebra_pSubring]
  intro x _
  rw [htop]
  exact IntermediateField.mem_top

/-- **The separability** (Volume 9, Theorem 7.3.4, part 1, which is Theorem 6.6.3, part 1, of the handbook). Let `F` be finitely generated over `k`, let `insert t B` be a `p`-basis of `F` over `k` with `t ∉ B`, and let `t' ∉ L(B)` with `L = k F^p`. Then `F` is separable algebraic over `k(B, t')`. This uses Lemma 3.55.5, part 2 (`Singularity.T1PBasisExists.isSeparable_adjoin_of_isPBasis`). -/
theorem isSeparable_adjoin_insert [Algebra.EssFiniteType k F] {B : Finset F} {t t' : F}
    (htB : t ∉ B) (hB : IsPBasis k p (insert t B))
    (ht' : t' ∉ IntermediateField.adjoin (pSubring (K := F) k p) (B : Set F)) :
    Algebra.IsSeparable (IntermediateField.adjoin k ((insert t' B : Finset F) : Set F)) F :=
  T1PBasisExists.isSeparable_adjoin_of_isPBasis (isPBasis_insert htB hB ht')

/-- **Part 1 of Theorem 7.3.4** (Volume 9 of the handbook, which is Theorem 6.6.3, part 1). Let `F` be finitely generated over `k`, let `insert t B` be a `p`-basis of `F` over `k` with `t ∉ B`, and let `a ∈ F`. Then for all `λ ∈ k` but at most one, `insert (a + λ t) B` is a `p`-basis of `F` over `k`, and `F` is separable algebraic over `k(B, a + λ t)`. -/
theorem exists_forall_ne_isPBasis [Algebra.EssFiniteType k F] {B : Finset F} {t : F}
    (htB : t ∉ B) (hB : IsPBasis k p (insert t B)) (a : F) :
    ∃ Λ : Set k, Λ.Subsingleton ∧ ∀ l : k, l ∉ Λ →
      IsPBasis k p (insert (a + algebraMap k F l * t) B) ∧
        Algebra.IsSeparable
          (IntermediateField.adjoin k ((insert (a + algebraMap k F l * t) B : Finset F) : Set F)) F :=
  ⟨_, subsingleton_mem_adjoin htB hB a, fun _ hl =>
    ⟨isPBasis_insert htB hB hl, isSeparable_adjoin_insert htB hB hl⟩⟩

end PBasis

end T3PrimitiveElement

end Singularity
