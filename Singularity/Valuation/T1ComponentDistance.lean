/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T1DistanceLink

/-!
# The distance of the components and the bound `hCw` of kernel 13

This file is part of the Lean proof of Target T1 (milestone S10). It proves Lemmas A3.15 and A3.16 of the proof of T1 in cut form. Then it proves the bound `hCw` of kernel 13 from these lemmas for each lower bound `ℓ` of the distance. So the hypothesis `hcut` of `Singularity.exists_dominantIndex_one_of_descent_of_cut` is not necessary.

## The setting

The valuations are multiplicative, so a smaller value means a nearer element. Let `E` be the radical base `K_E`, and let `Ω` be the field `L K_E`, where `L = N(θ)` is the Artin-Schreier defect extension. The field `Ω` has a value grading `VΩ` (`Singularity.IsValueGrading`): in Target T1, `VΩ a = y ^ a L`. The descent writes `f₀ = F + ∑_{a ∈ S} (C_a ^ p - C_a)`, where `C_a` has the degree `a ≠ 0`. With `T = θ - ∑_a C_a(t)`, the Artin-Schreier equation `θ ^ p - θ = f₀(t)` gives `T ^ p - T = F(t)`.

## Main results

* `Singularity.exists_lowerBound_mul_lt`: an archimedean step. If `ℓ ≠ 0` is a lower bound of a family `s` and `B < A`, then some lower bound `ℓ' ≥ ℓ` and some index `i` have `s i * B < A * ℓ'`.
* `Singularity.IsValueGrading.valuation_le_valuation_sum`: each component of a graded sum has a value at most the value of the sum. This is the core of Lemma A3.16.
* `Singularity.IsValueGrading.exists_valuation_sub_lt_of_sum`: the projection to a component. If the elements of `E` are graded sums and some `w (∑_a z_a - e)` with `e ∈ E` is less than `r`, then for each `a` some `w (z_a - c)` with `c ∈ E` is less than `r`.
* `Singularity.exists_valuation_component_sub_lt_of_artinSchreier`: Lemmas A3.15 and A3.16 in cut form. Let `T = θ - ∑_{a ∈ S} z_a`, `T ^ p - T = g` and `1 < r`. If some `w (g - c)` with `c ∈ E` is less than `r ^ p`, then each component `z_a` has some `w (z_a - b)` with `b ∈ E` less than `r`.
* `Singularity.isLinearlyDominant_of_le`: `M(f) = {1}` for an endpoint `γ` gives `M(f) = {1}` for each endpoint `0 < γ' ≤ γ`.
* `Singularity.IsTranscendentalPseudoLimit.exists_valuation_sub_lt_of_isLinearlyDominant`: if `M(P) = {1}` at `w (t - a₀)`, then the distance of `P(t)` is given by the index `1` (Lemma A3.1 with `1 ∈ M`).
* `Singularity.IsTranscendentalPseudoLimit.endpointWeight_pow_le_of_artinSchreierCut`: the bound `hCw` for each lower bound `ℓ` of the distance of `t`, from the cut form of Lemmas A3.15 and A3.16.
* `Singularity.IsTranscendentalPseudoLimit.exists_valuation_sub_lt_of_isGLB`: if `ℓ` is the greatest lower bound and a value, then the hypothesis `hcut` of `Singularity.exists_dominantIndex_one_of_descent_of_cut` holds as stated.
* `Singularity.exists_valuation_aeval_sub_lt_of_artinSchreier`: Lemmas A3.15 and A3.16 for the components `D_a(t)` of the descent.
* `Singularity.exists_dominantIndex_one_of_descent_of_artinSchreier`: kernel 13 without `exists_pow_of_top` and without `hCw` or `hcut`.

## The proof

For Lemma A3.15: the Artin-Schreier endpoint (`Singularity.artinSchreier_cut_iff`) over `E` in `Ω` gives `e ∈ E` with `w (T - e) < r`. For Lemma A3.16: `-(T - e) = -θ + ∑_a z_a + e`, and `e` is a graded sum `∑_a d_a`. The components of different degrees have different values, so the value of the sum is the largest value of a component. So `w (z_a + d_a) < r` for each `a ∈ S`.

For `hCw`: let `β = w(D^[i](t))`, `φ = w(F'(t))` and `m = φ ℓ ≥ 1`. Assume that `(β ℓ ^ i) ^ p > m`. The archimedean step gives a lower bound `ℓ' ≥ ℓ` and `a ∈ E` with `w (t - a) m < (β ℓ ^ i) ^ p ℓ'`. With `r = β ℓ' ^ i` this gives `φ w (t - a) < r ^ p`, because `i p ≥ 1`. Since `M(F) = {1}` near `t`, Lemma A3.1 gives `c ∈ E` with `w (F(t) - c) < r ^ p`. Also `1 < r`, because `1 ≤ m ≤ φ w (t - a) < r ^ p`. Lemmas A3.15 and A3.16 give `b ∈ E` with `w (D(t) - b) < r`. Lemma A3.1 for `D` then gives `a₃ ∈ E` with `β w (t - a₃) ^ i < r = β ℓ' ^ i`. This contradicts `ℓ' ≤ w (t - a₃)`.

## Corrections to the notes

* The hypothesis `hcut` of `Singularity.exists_dominantIndex_one_of_descent_of_cut` uses the weight `m = φ ℓ` of an arbitrary lower bound `ℓ`. If `ℓ` is smaller than the endpoint, then `hcut` is stronger than Lemmas A3.15 and A3.16, and it can be false. The true statement is the cut form with the distance of `F(t)`: `∃ c, w (F(t) - c) < r ^ p`. This file proves `hcut` as stated only if `ℓ` is the greatest lower bound (`Singularity.IsTranscendentalPseudoLimit.exists_valuation_sub_lt_of_isGLB`). The bound `hCw` that kernel 13 uses is true for each lower bound `ℓ`, and this file proves it.
* Lemma A3.15 needs `μ' ≤ 0` in additive notation, which is `1 ≤ m`. The notes get it from Lemma A3.6, which needs Hensel's lemma and the defectless property of `K_E`. In the form with a lower bound `ℓ`, the bound `1 ≤ φ ℓ` does not follow from `1 ≤ φ λ` for the endpoint `λ`. So `hm` stays a hypothesis.
* The fact `1 ∈ M(F)` is used at points `w (t - a)` near the endpoint and not only at `ℓ`. So this file uses `M(F) = {1}` at a value `w (t - a₀)` (`hF₀`). It gives `M(F) = {1}` at `ℓ` (`Singularity.isLinearlyDominant_of_le`). Kernel 10 (`Singularity.IsTranscendentalPseudoLimit.exists_frobeniusReduction`) gives `M = {1}` at each `ℓ ≠ 0` below `w (t - c n)`, so at a value `w (t - c (n + 1))`.

## Hypotheses that the file does not prove

* `hm`: the bound `1 ≤ m` (Lemma A3.6, Hensel's lemma and the defectless property, Level 3).
* `hF₀`: `M(F) = {1}` at a value `w (t - a₀)` with `a₀ ∈ E` (kernel 10 and the descent).
* `hE`: each element of `K_E` is a graded sum `∑_a d_a` with `d_a` of degree `a`. In Target T1 this is `K_E = ⊕_a y ^ a K`.
* The value grading `VΩ` of `L K_E`, the immediate extension `L K_E / K_E`, the graded `p`-basis of `K_E`, and the archimedean value group (rank one).
* The other hypotheses of kernel 13: `htie`, the existence of `F`, `S` and `C_a`, and the other fields of `Singularity.ZeroDistanceData`.
* The approximation type (Lemma A2) is a hypothesis of Level 1.

Target T1 is not proved here. Local uniformization in characteristic `p` in dimension 4 or more is open, and this file does not prove it.

## References

* The handbook, Volume 9, Chapter 4, Lemma 4.2.18 and Theorem 4.4.4.
-/

open Finset Polynomial

namespace Singularity

section Archimedean

variable {ι Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

/-- **A lower bound near the family.** Let the value group be archimedean, let `ℓ ≠ 0` be a lower bound of the family `s`, and let `B < A` with `B ≠ 0`. Then there are a lower bound `ℓ' ≥ ℓ` of `s` and an index `i` with `s i * B < A * ℓ'`. In additive notation, some value of the family is less than `ℓ' + (A - B)` for a lower bound `ℓ'`. The greatest lower bound need not be a value. -/
theorem exists_lowerBound_mul_lt [MulArchimedean Γ₀] (s : ι → Γ₀) (i₀ : ι) {ℓ A B : Γ₀}
    (hℓ0 : ℓ ≠ 0) (hℓ : ∀ i, ℓ ≤ s i) (hB : B ≠ 0) (hBA : B < A) :
    ∃ ℓ', (∀ i, ℓ' ≤ s i) ∧ ℓ ≤ ℓ' ∧ ∃ i, s i * B < A * ℓ' := by
  by_contra hne
  simp only [not_exists, not_and, not_lt] at hne
  obtain ⟨κ, rfl⟩ : ∃ κ, A = κ * B := ⟨A * B⁻¹, (inv_mul_cancel_right₀ hB A).symm⟩
  have hκ : 1 < κ := by
    by_contra h
    have h' : κ * B ≤ 1 * B := mul_le_mul_left (not_lt.mp h) B
    rw [one_mul] at h'
    exact absurd hBA (not_lt.mpr h')
  have hstep : ∀ ℓ', (∀ i, ℓ' ≤ s i) → ℓ ≤ ℓ' → ∀ i, κ * ℓ' ≤ s i := by
    intro ℓ' h1 h2 i
    refine le_of_mul_le_mul_right ?_ (zero_lt_iff.mpr hB)
    rw [mul_right_comm]
    exact hne ℓ' h1 h2 i
  have hpow : ∀ n : ℕ, ∀ i, κ ^ n * ℓ ≤ s i := by
    intro n
    induction n with
    | zero => simpa only [pow_zero, one_mul] using hℓ
    | succ n ih =>
      intro i
      rw [pow_succ', mul_assoc]
      exact hstep _ ih (le_mul_of_one_le_left zero_le (one_le_pow₀ hκ.le)) i
  obtain ⟨n, hn⟩ := MulArchimedean.arch (s i₀ * ℓ⁻¹) hκ
  have h1 : s i₀ ≤ κ ^ n * ℓ :=
    calc s i₀ = s i₀ * ℓ⁻¹ * ℓ := (inv_mul_cancel_right₀ hℓ0 _).symm
      _ ≤ κ ^ n * ℓ := mul_le_mul_left hn ℓ
  have h2 : κ ^ n * ℓ < κ ^ (n + 1) * ℓ :=
    mul_lt_mul_of_pos_right (pow_lt_pow_right₀ hκ (Nat.lt_succ_self n)) (zero_lt_iff.mpr hℓ0)
  exact absurd (h1.trans_lt h2) (not_lt.mpr (hpow (n + 1) i₀))

end Archimedean

section Grading

variable {L Γ₀ G : Type*} [Field L] [LinearOrderedCommGroupWithZero Γ₀] [Zero G]
  {w : Valuation L Γ₀} {V : G → AddSubmonoid L}

/-- In characteristic `p`, an additive submonoid is closed under negation, because `-y = (p - 1) y`. -/
theorem neg_mem_of_charP (p : ℕ) [Fact p.Prime] [CharP L p] {A : AddSubmonoid L} {y : L}
    (hy : y ∈ A) : -y ∈ A := by
  have h : -y = (p - 1) • y := by
    rw [eq_comm, ← add_eq_zero_iff_eq_neg, ← succ_nsmul,
      Nat.sub_add_cancel (Fact.out : p.Prime).one_le, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  rw [h]
  exact AddSubmonoid.nsmul_mem _ hy _

/-- **A component of a graded sum** (Lemma A3.16 of the proof of T1, core). Let `z_a` have the degree `a` for each `a ∈ Z`. Then the value of each component `z_b` with `b ∈ Z` is at most the value of `∑_{a ∈ Z} z_a`. In additive notation, `ν(∑_a z_a) = min_a ν(z_a)`. -/
theorem IsValueGrading.valuation_le_valuation_sum (hV : IsValueGrading w V) {Z : Finset G}
    {z : G → L} (hz : ∀ a ∈ Z, z a ∈ V a) {b : G} (hb : b ∈ Z) :
    w (z b) ≤ w (∑ a ∈ Z, z a) := by
  have hsum := valuation_sum_eq_sup' w ⟨b, hb⟩ (f := z) fun i hi j hj h h0 => by
    by_contra hij
    have hzi : z i ≠ 0 := fun h' => h0 (by rw [h', map_zero])
    have hzj : z j ≠ 0 := fun h' => h0 (by rw [h, h', map_zero])
    exact hV.valuation_ne hij (hz i hi) (hz j hj) hzi hzj h
  rw [hsum]
  exact le_sup' (fun a => w (z a)) hb

/-- **The projection to a component** (Lemma A3.16 of the proof of T1). Let `L` have characteristic `p`, and let each element of the subfield `E` be a graded sum `∑_{a ∈ U} d_a` with `d_a` of degree `a`. Let `z_a` have the degree `a` for each `a ∈ S`, and let `w (∑_{a ∈ S} z_a - e) < r` for some `e ∈ E`. Then for each `b ∈ S` some `c ∈ E` has `w (z_b - c) < r`. In additive notation, the distance of each component from `E` is at least the distance of the sum. -/
theorem IsValueGrading.exists_valuation_sub_lt_of_sum {E : Type*} [Field E] [Algebra E L]
    (p : ℕ) [Fact p.Prime] [CharP L p] (hV : IsValueGrading w V)
    (hE : ∀ e : E, ∃ U : Finset G, ∃ d : G → E,
      e = ∑ a ∈ U, d a ∧ ∀ a ∈ U, algebraMap E L (d a) ∈ V a)
    {S : Finset G} {z : G → L} (hz : ∀ a ∈ S, z a ∈ V a) {r : Γ₀} {e : E}
    (he : w (∑ a ∈ S, z a - algebraMap E L e) < r) {b : G} (hb : b ∈ S) :
    ∃ c : E, w (z b - algebraMap E L c) < r := by
  classical
  obtain ⟨U, d, rfl, hd⟩ := hE e
  have hmem : ∀ a ∈ S ∪ U,
      (if a ∈ S then z a else 0) - algebraMap E L (if a ∈ U then d a else 0) ∈ V a := by
    intro a _
    rw [sub_eq_add_neg]
    refine add_mem ?_ (neg_mem_of_charP p ?_)
    · split_ifs with h
      · exact hz a h
      · exact zero_mem _
    · split_ifs with h
      · exact hd a h
      · rw [map_zero]
        exact zero_mem _
  have h1 : ∑ a ∈ S ∪ U, (if a ∈ S then z a else 0) = ∑ a ∈ S, z a := by
    rw [sum_ite_mem, union_inter_cancel_left]
  have h2 : ∑ a ∈ S ∪ U, algebraMap E L (if a ∈ U then d a else 0) =
      algebraMap E L (∑ a ∈ U, d a) := by
    rw [← map_sum, sum_ite_mem, union_inter_cancel_right]
  have h := hV.valuation_le_valuation_sum hmem (mem_union_left U hb)
  rw [sum_sub_distrib, h1, h2, ite_eq_left hb] at h
  exact ⟨_, h.trans_lt he⟩

end Grading

section ArtinSchreier

variable {E Ω Γ₀ G ι : Type*} [Field E] [Field Ω] [Algebra E Ω]
  [LinearOrderedCommGroupWithZero Γ₀] [Zero G] [Fintype ι] {vE : Valuation E Γ₀}
  {w : Valuation Ω Γ₀} {p : ℕ} [Fact p.Prime] {x : ι → E}

/-- **Lemmas A3.15 and A3.16 in cut form.** Let `x` be a graded `p`-basis of `E`, let `Ω` be an immediate extension of characteristic `p`, and let the value group be archimedean. Let `VΩ` be a value grading of `Ω` such that each element of `E` is a graded sum. Let `θ` have the degree `0`, let `z_a` have the degree `a ≠ 0` for each `a ∈ S`, and let `T = θ - ∑_{a ∈ S} z_a` satisfy `T ^ p - T = g`. Let `1 < r`, and let some `c ∈ E` have `w (g - c) < r ^ p`. Then for each `b ∈ S` some `c ∈ E` has `w (z_b - c) < r`.

In additive notation: if the distance `μ'` of `g` from `E` is at most `0`, then the distance of each component `z_b` from `E` is at least `μ' / p`. -/
theorem exists_valuation_component_sub_lt_of_artinSchreier [CharP Ω p] [MulArchimedean Γ₀]
    (hB : GradedPBasis vE p x) (hL : ImmediateOver vE w) {V : G → AddSubmonoid Ω}
    (hV : IsValueGrading w V)
    (hE : ∀ e : E, ∃ U : Finset G, ∃ d : G → E,
      e = ∑ a ∈ U, d a ∧ ∀ a ∈ U, algebraMap E Ω (d a) ∈ V a)
    {θ g : Ω} (hθ : θ ∈ V 0) {S : Finset G} (hS : (0 : G) ∉ S) {z : G → Ω}
    (hz : ∀ a ∈ S, z a ∈ V a)
    (hg : (θ - ∑ a ∈ S, z a) ^ p - (θ - ∑ a ∈ S, z a) = g) {r : Γ₀} (hr : 1 < r)
    (hc : ∃ c : E, w (g - algebraMap E Ω c) < r ^ p) {b : G} (hb : b ∈ S) :
    ∃ c : E, w (z b - algebraMap E Ω c) < r := by
  classical
  obtain ⟨e, he⟩ := (artinSchreier_cut_iff hB hL hg hr).2 hc
  obtain ⟨z', hz'⟩ : ∃ z' : G → Ω, z' = fun a => if a = 0 then -θ else z a := ⟨_, rfl⟩
  have h0 : z' 0 = -θ := by simp [hz']
  have hzS : ∀ a ∈ S, z' a = z a := fun a ha => by
    simp [hz', show a ≠ 0 from fun h => hS (h ▸ ha)]
  have hz'S : ∀ a ∈ insert 0 S, z' a ∈ V a := by
    intro a ha
    rcases mem_insert.1 ha with rfl | ha
    · rw [h0]
      exact neg_mem_of_charP p hθ
    · rw [hzS a ha]
      exact hz a ha
  have hsum : ∑ a ∈ insert 0 S, z' a - algebraMap E Ω (-e) =
      -(θ - ∑ a ∈ S, z a - algebraMap E Ω e) := by
    rw [sum_insert hS, sum_congr rfl hzS, h0, map_neg]
    ring
  obtain ⟨c, hc'⟩ := hV.exists_valuation_sub_lt_of_sum p hE hz'S (e := -e)
    (by rw [hsum, Valuation.map_neg]; exact he) (mem_insert_of_mem hb)
  exact ⟨c, hzS b hb ▸ hc'⟩

end ArtinSchreier

section Dominance

variable {L Γ₀ : Type*} [Field L] [LinearOrderedCommGroupWithZero Γ₀] (w : Valuation L Γ₀)

/-- **Linear dominance for a smaller endpoint.** If `M(f) = {1}` for the endpoint `γ`, then `M(f) = {1}` for each endpoint `γ'` with `0 < γ' ≤ γ`. In additive notation, the line of slope `1` stays strictly below the other lines to the right. -/
theorem isLinearlyDominant_of_le {t : L} {f : L[X]} {γ γ' : Γ₀}
    (hf : IsLinearlyDominant w t γ f) (hγ' : γ' ≠ 0) (h : γ' ≤ γ) :
    IsLinearlyDominant w t γ' f := by
  intro j hj
  rcases h.lt_or_eq with hlt | rfl
  · have hβ : w ((hasseDeriv 1 f).eval t) ≠ 0 := by
      intro h0
      have h2 := hf 2 le_rfl
      simp only [endpointWeight, h0, zero_mul] at h2
      exact not_lt.mpr zero_le h2
    exact mul_pow_lt_mul_pow_of_le (by omega : 1 < j) hβ hγ' hlt (hf j hj).le
  · exact hf j hj

end Dominance

section Transcendental

variable {K F : Type*} [Field K] [Field F] [Algebra K F] {W : ValuationSubring F} {t : F}

namespace IsTranscendentalPseudoLimit

variable {c : ℕ → K} (hT : IsTranscendentalPseudoLimit W c t)
include hT

/-- **The distance of `P(t)` with `1 ∈ M`.** Let `M(P) = {1}` for the endpoint `w (t - a₀)` with `a₀ ∈ K`. If `w(P'(t)) * w (t - a) < R` for some `a ∈ K`, then some `b ∈ K` has `w (P(t) - b) < R`. In additive notation, the distance of `P(t)` from `K` is `β_1 + λ`. -/
theorem exists_valuation_sub_lt_of_isLinearlyDominant (P : K[X]) {a₀ : K}
    (hP : IsLinearlyDominant W.valuation t (W.valuation (t - algebraMap K F a₀))
      (P.map (algebraMap K F)))
    {a : K} {R : W.ValueGroup}
    (ha : W.valuation (aeval t (hasseDeriv 1 P)) * W.valuation (t - algebraMap K F a) < R) :
    ∃ b : K, W.valuation (aeval t P - algebraMap K F b) < R := by
  obtain ⟨a₂, h₂le, h₂lt⟩ : ∃ a₂ : K,
      W.valuation (t - algebraMap K F a₂) ≤ W.valuation (t - algebraMap K F a₀) ∧
        W.valuation (aeval t (hasseDeriv 1 P)) * W.valuation (t - algebraMap K F a₂) < R := by
    rcases le_total (W.valuation (t - algebraMap K F a)) (W.valuation (t - algebraMap K F a₀))
      with h | h
    · exact ⟨a, h, ha⟩
    · exact ⟨a₀, le_rfl, (mul_le_mul_right h _).trans_lt ha⟩
  have hdom := isLinearlyDominant_of_le W.valuation hP (hT.valuation_sub_ne_zero a₂) h₂le
  have hφ0 : W.valuation (aeval t (hasseDeriv 1 P)) ≠ 0 := by
    intro h0
    have h2 := hdom 2 le_rfl
    rw [endpointWeight_map_algebraMap, endpointWeight_map_algebraMap, h0, zero_mul] at h2
    exact not_lt.mpr zero_le h2
  have hdeg : 0 < P.natDegree := by
    by_contra h
    apply hφ0
    rw [hasseDeriv_eq_zero_of_lt_natDegree P 1 (by omega), map_zero, map_zero]
  have hmax : taylorMax W t P (W.valuation (t - algebraMap K F a₂)) ≤
      W.valuation (aeval t (hasseDeriv 1 P)) * W.valuation (t - algebraMap K F a₂) := by
    unfold taylorMax
    refine Finset.sup_le fun j hj => ?_
    rcases eq_or_ne j 1 with rfl | hj1
    · rw [pow_one]
    · have h2 := hdom j (by have := (mem_Icc.1 hj).1; omega)
      rw [endpointWeight_map_algebraMap, endpointWeight_map_algebraMap, pow_one] at h2
      exact h2.le
  exact (hT.exists_valuation_sub_lt_iff P hdeg R).2 ⟨a₂, hmax.trans_lt h₂lt⟩

/-- **The bound `hCw` from Lemmas A3.15 and A3.16.** Let the value group be archimedean, and let `ℓ` be at most each value `w (t - a)` with `a ∈ K`. Let `M(P) = {1}` for the endpoint `w (t - a₀)`, and let the weight `m` of the index `1` of `P` for `ℓ` be at least `1`. Let `n ≠ 0`, and assume the cut form of Lemmas A3.15 and A3.16 for `g`: for each `r > 1`, if some `w (P(t) - c)` is less than `r ^ n`, then some `w (g(t) - b)` is less than `r`. Then the `n`-th power of each weight of `g` with an index `i ≥ 1` is at most `m`.

The endpoint `ℓ` need not be the greatest lower bound, and the greatest lower bound need not be a value. -/
theorem endpointWeight_pow_le_of_artinSchreierCut [MulArchimedean W.ValueGroup]
    {ℓ : W.ValueGroup} (hℓ : ∀ a : K, ℓ ≤ W.valuation (t - algebraMap K F a)) (P : K[X])
    {a₀ : K} (hP : IsLinearlyDominant W.valuation t (W.valuation (t - algebraMap K F a₀))
      (P.map (algebraMap K F)))
    (hm : 1 ≤ endpointWeight W.valuation t ℓ (P.map (algebraMap K F)) 1) (g : K[X]) {n : ℕ}
    (hn : n ≠ 0)
    (hcut : ∀ r : W.ValueGroup, 1 < r →
      (∃ c : K, W.valuation (aeval t P - algebraMap K F c) < r ^ n) →
        ∃ b : K, W.valuation (aeval t g - algebraMap K F b) < r)
    {i : ℕ} (hi : 1 ≤ i) :
    endpointWeight W.valuation t ℓ (g.map (algebraMap K F)) i ^ n ≤
      endpointWeight W.valuation t ℓ (P.map (algebraMap K F)) 1 := by
  rw [endpointWeight_map_algebraMap, pow_one] at hm
  rw [endpointWeight_map_algebraMap, endpointWeight_map_algebraMap, pow_one]
  set β := W.valuation (aeval t (hasseDeriv i g)) with hβ
  set φ := W.valuation (aeval t (hasseDeriv 1 P)) with hφ
  by_contra hlt
  rw [not_le] at hlt
  have hm0 : φ * ℓ ≠ 0 := (zero_lt_one.trans_le hm).ne'
  have hℓ0 : ℓ ≠ 0 := right_ne_zero_of_mul hm0
  have hx0 : β * ℓ ^ i ≠ 0 := by
    intro h
    rw [h, zero_pow hn] at hlt
    exact not_lt.mpr zero_le hlt
  have hβ0 : β ≠ 0 := left_ne_zero_of_mul hx0
  obtain ⟨ℓ', hℓ', hℓℓ', a, ha⟩ := exists_lowerBound_mul_lt
    (fun a : K => W.valuation (t - algebraMap K F a)) a₀ hℓ0 hℓ hm0 hlt
  have hkey : (β * ℓ ^ i) ^ n * ℓ' ≤ (β * ℓ' ^ i) ^ n * ℓ := by
    obtain ⟨k, hk⟩ : ∃ k, i * n = k + 1 :=
      ⟨i * n - 1, by have := Nat.mul_pos hi (Nat.pos_of_ne_zero hn); omega⟩
    have h1 : ℓ ^ (k + 1) * ℓ' ≤ ℓ' ^ (k + 1) * ℓ :=
      calc ℓ ^ (k + 1) * ℓ' = ℓ ^ k * (ℓ * ℓ') := by rw [pow_succ, mul_assoc]
        _ ≤ ℓ' ^ k * (ℓ * ℓ') := mul_le_mul_left (pow_le_pow_left₀ zero_le hℓℓ' k) _
        _ = ℓ' ^ (k + 1) * ℓ := by rw [pow_succ, mul_assoc, mul_comm ℓ ℓ']
    calc (β * ℓ ^ i) ^ n * ℓ' = β ^ n * (ℓ ^ (k + 1) * ℓ') := by
          rw [mul_pow, ← pow_mul, hk, mul_assoc]
      _ ≤ β ^ n * (ℓ' ^ (k + 1) * ℓ) := mul_le_mul_right h1 _
      _ = (β * ℓ' ^ i) ^ n * ℓ := by rw [mul_pow, ← pow_mul, hk, mul_assoc]
  have hφs : φ * W.valuation (t - algebraMap K F a) < (β * ℓ' ^ i) ^ n := by
    refine lt_of_mul_lt_mul_right ?_ (zero_le : (0 : W.ValueGroup) ≤ ℓ)
    calc φ * W.valuation (t - algebraMap K F a) * ℓ =
          W.valuation (t - algebraMap K F a) * (φ * ℓ) := by
          rw [mul_comm φ, mul_assoc]
      _ < (β * ℓ ^ i) ^ n * ℓ' := ha
      _ ≤ (β * ℓ' ^ i) ^ n * ℓ := hkey
  have hr : 1 < β * ℓ' ^ i := by
    have h1 : 1 < (β * ℓ' ^ i) ^ n :=
      hm.trans_lt (lt_of_le_of_lt (mul_le_mul_right (hℓ a) φ) hφs)
    by_contra h
    exact absurd h1 (not_lt.mpr (pow_le_one₀ zero_le (not_lt.mp h)))
  obtain ⟨b, hb⟩ := hcut _ hr (hT.exists_valuation_sub_lt_of_isLinearlyDominant P hP hφs)
  have hgi : hasseDeriv i g ≠ 0 := by
    intro h
    apply hβ0
    rw [hβ, h, map_zero, map_zero]
  have hid : i ≤ g.natDegree := by
    by_contra h
    exact hgi (hasseDeriv_eq_zero_of_lt_natDegree g i (not_le.mp h))
  obtain ⟨a₃, ha₃⟩ := hT.exists_taylorMax_lt g (by omega) b
  have h1 : β * ℓ' ^ i ≤ taylorMax W t g (W.valuation (t - algebraMap K F a₃)) :=
    (mul_le_mul_right (pow_le_pow_left₀ zero_le (hℓ' a₃) i) _).trans
      (le_taylorMax g _ (mem_Icc.mpr ⟨hi, hid⟩))
  exact lt_irrefl _ (h1.trans_lt (ha₃.trans hb))

/-- **The hypothesis `hcut` at the greatest lower bound.** Let `ℓ` be the greatest lower bound of the values `w (t - a)` with `a ∈ K`. Let `M(P) = {1}` for the endpoint `w (t - a₀)`, let the weight `m` of the index `1` of `P` for `ℓ` be at least `1`, and assume the cut form of Lemmas A3.15 and A3.16 for `g`. Then for each `r` with `m < r ^ n` some `b ∈ K` has `w (g(t) - b) < r`. This is the hypothesis `hcut` of `Singularity.exists_dominantIndex_one_of_descent_of_cut`. It needs that the endpoint is a value. For a lower bound below the endpoint it can be false. -/
theorem exists_valuation_sub_lt_of_isGLB {ℓ : W.ValueGroup}
    (hℓ : IsGLB (Set.range fun a : K => W.valuation (t - algebraMap K F a)) ℓ) (P : K[X])
    {a₀ : K} (hP : IsLinearlyDominant W.valuation t (W.valuation (t - algebraMap K F a₀))
      (P.map (algebraMap K F)))
    (hm : 1 ≤ endpointWeight W.valuation t ℓ (P.map (algebraMap K F)) 1) (g : K[X]) {n : ℕ}
    (hcut : ∀ r : W.ValueGroup, 1 < r →
      (∃ c : K, W.valuation (aeval t P - algebraMap K F c) < r ^ n) →
        ∃ b : K, W.valuation (aeval t g - algebraMap K F b) < r)
    {r : W.ValueGroup} (hr : endpointWeight W.valuation t ℓ (P.map (algebraMap K F)) 1 < r ^ n) :
    ∃ b : K, W.valuation (aeval t g - algebraMap K F b) < r := by
  rw [endpointWeight_map_algebraMap, pow_one] at hm hr
  set φ := W.valuation (aeval t (hasseDeriv 1 P)) with hφ
  have hφ0 : φ ≠ 0 := left_ne_zero_of_mul (zero_lt_one.trans_le hm).ne'
  obtain ⟨a, ha⟩ : ∃ a : K, W.valuation (t - algebraMap K F a) < φ⁻¹ * r ^ n := by
    by_contra h
    simp only [not_exists, not_lt] at h
    have h1 : φ⁻¹ * r ^ n ≤ ℓ := hℓ.2 (by rintro _ ⟨a, rfl⟩; exact h a)
    have h2 := mul_le_mul_right h1 φ
    rw [mul_inv_cancel_left₀ hφ0] at h2
    exact absurd hr (not_lt.mpr h2)
  have hφa : φ * W.valuation (t - algebraMap K F a) < r ^ n :=
    calc φ * W.valuation (t - algebraMap K F a) < φ * (φ⁻¹ * r ^ n) :=
          mul_lt_mul_of_pos_left ha (zero_lt_iff.mpr hφ0)
      _ = r ^ n := mul_inv_cancel_left₀ hφ0 _
  have hr1 : 1 < r := by
    by_contra h
    exact absurd (hm.trans_lt hr) (not_lt.mpr (pow_le_one₀ zero_le (not_lt.mp h)))
  exact hcut r hr1 (hT.exists_valuation_sub_lt_of_isLinearlyDominant P hP hφa)

end IsTranscendentalPseudoLimit

end Transcendental

section Descent

variable {K N M G ι : Type*} [Field K] [Field N] [Field M] [Algebra K N] [Algebra N M]
  [Algebra K M] [IsScalarTower K N M] [Zero G] [Fintype ι] {W : ValuationSubring M}
  {v : Valuation K W.ValueGroup} {wN : Valuation N W.ValueGroup} {c : ℕ → K} {t : N}
  {ℓ : W.ValueGroup} {p : ℕ} [Fact p.Prime] [CharP K p] {x : ι → K}

/-- **Lemmas A3.15 and A3.16 for the components of the descent.** Let `M = N K_E` with the value grading `V`, and let `E = K_E`. Let `Ω = L K_E` contain `M`, with a valuation that extends the valuation of `M` and a value grading `VΩ` that contains the image of `V`. Let `x` be a graded `p`-basis of `E`, let `Ω` be immediate over `E`, and let the value group be archimedean. Let each element of `E` be a graded sum. Let `f₀ = F + ∑_{a ∈ S} (C_a ^ p - C_a)` in `M[X]` with `F = FE` and `C_a = D_a` over `E`, where `C_a` has the degree `a ≠ 0`. Let `θ` have the degree `0` and `θ ^ p - θ = f₀(t)`. Let `1 < r`, and let some `w (FE(t) - e)` with `e ∈ E` be less than `r ^ p`. Then for each `a ∈ S` some `w (D_a(t) - b)` with `b ∈ E` is less than `r`. -/
theorem exists_valuation_aeval_sub_lt_of_artinSchreier {E Ω ιE : Type*} [Field E] [Field Ω]
    [Algebra E M] [Algebra M Ω] [Algebra E Ω] [IsScalarTower E M Ω] [Fintype ιE]
    [MulArchimedean W.ValueGroup] [CharP M p] {vE : Valuation E W.ValueGroup}
    {wΩ : Valuation Ω W.ValueGroup} {xE : ιE → E} (hBE : GradedPBasis vE p xE)
    (hLE : ImmediateOver vE wΩ) (hMΩ : ∀ y : M, wΩ (algebraMap M Ω y) = W.valuation y)
    {V : G → AddSubmonoid M} (hV : IsValueGrading W.valuation V)
    (hV0 : ∀ y : N, algebraMap N M y ∈ V 0) {VΩ : G → AddSubmonoid Ω}
    (hVΩ : IsValueGrading wΩ VΩ) (hVVΩ : ∀ a, ∀ y ∈ V a, algebraMap M Ω y ∈ VΩ a)
    (hE : ∀ e : E, ∃ U : Finset G, ∃ d : G → E,
      e = ∑ a ∈ U, d a ∧ ∀ a ∈ U, algebraMap E M (d a) ∈ V a)
    {f₀ : N[X]} {S : Finset G} (hS : (0 : G) ∉ S) {C : G → M[X]}
    (hC : ∀ a ∈ S, ∀ n, (C a).coeff n ∈ V a) {FE : E[X]} {D : G → E[X]}
    (hD : ∀ a ∈ S, C a = (D a).map (algebraMap E M))
    (hf₀ : f₀.map (algebraMap N M) = FE.map (algebraMap E M) + ∑ a ∈ S, (C a ^ p - C a))
    {θ : Ω} (hθ0 : θ ∈ VΩ 0) (hθ : θ ^ p - θ = algebraMap M Ω (algebraMap N M (f₀.eval t)))
    {r : W.ValueGroup} (hr : 1 < r)
    (hc : ∃ e : E, W.valuation (aeval (algebraMap N M t) FE - algebraMap E M e) < r ^ p)
    {a : G} (ha : a ∈ S) :
    ∃ b : E, W.valuation (aeval (algebraMap N M t) (D a) - algebraMap E M b) < r := by
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap M Ω).injective p
  have hz : ∀ a ∈ S, algebraMap M Ω (aeval (algebraMap N M t) (D a)) ∈ VΩ a := by
    intro a ha
    refine hVVΩ a _ ?_
    have h := hV.eval_hasseDeriv_mem (hV0 t) (hC a ha) 0
    rwa [hasseDeriv_zero', hD a ha, eval_map_algebraMap] at h
  have hE' : ∀ e : E, ∃ U : Finset G, ∃ d : G → E,
      e = ∑ a ∈ U, d a ∧ ∀ a ∈ U, algebraMap E Ω (d a) ∈ VΩ a := by
    intro e
    obtain ⟨U, d, he, hd⟩ := hE e
    refine ⟨U, d, he, fun a ha => ?_⟩
    rw [IsScalarTower.algebraMap_apply E M Ω]
    exact hVVΩ a _ (hd a ha)
  have hev : algebraMap N M (f₀.eval t) = aeval (algebraMap N M t) FE +
      ∑ a ∈ S, (aeval (algebraMap N M t) (D a) ^ p - aeval (algebraMap N M t) (D a)) := by
    have h := congrArg (eval (algebraMap N M t)) hf₀
    rw [eval_map, eval₂_at_apply] at h
    rw [h, eval_add, eval_map_algebraMap, eval_finsetSum]
    refine congrArg (aeval (algebraMap N M t) FE + ·) (sum_congr rfl fun a ha => ?_)
    rw [eval_sub, eval_pow, hD a ha, eval_map_algebraMap]
  have hg : (θ - ∑ a ∈ S, algebraMap M Ω (aeval (algebraMap N M t) (D a))) ^ p -
      (θ - ∑ a ∈ S, algebraMap M Ω (aeval (algebraMap N M t) (D a))) =
        algebraMap M Ω (aeval (algebraMap N M t) FE) := by
    rw [sub_pow_char, sum_pow_char]
    rw [hev, map_add, map_sum] at hθ
    simp only [map_sub, map_pow] at hθ
    rw [sum_sub_distrib] at hθ
    linear_combination hθ
  obtain ⟨e, he⟩ := hc
  have hc' : ∃ c : E,
      wΩ (algebraMap M Ω (aeval (algebraMap N M t) FE) - algebraMap E Ω c) < r ^ p := by
    refine ⟨e, ?_⟩
    rw [IsScalarTower.algebraMap_apply E M Ω, ← map_sub (algebraMap M Ω), hMΩ]
    exact he
  obtain ⟨b, hb⟩ := exists_valuation_component_sub_lt_of_artinSchreier hBE hLE hVΩ hE' hθ0 hS hz
    hg hr hc' ha
  refine ⟨b, ?_⟩
  rw [← hMΩ, map_sub, ← IsScalarTower.algebraMap_apply E M Ω]
  exact hb

/-- **DI from the descent without `exists_pow_of_top` and `hCw` (kernel 13).** This is `Singularity.exists_dominantIndex_one_of_descent_of_cut`, where the hypothesis `hcut` is replaced by the setting of Lemmas A3.15 and A3.16. The representative is `F = FE` over `E = K_E`, and `M(F) = {1}` holds at a value `w (t - a₀)` with `a₀ ∈ E` (`hF₀`). The Artin-Schreier root `θ ∈ Ω = L K_E` has the degree `0`, and `θ ^ p - θ = f₀(t)`. Each element of `E` is a graded sum (`hE`). Then some representative `g` has `M(g) = {1}`, and the weight of the index `1` of `g` is at least `1`.

The endpoint `ℓ` is a lower bound of the distance and need not be a value. The hypotheses `hm`, `hF₀`, `hE`, the setting of `Ω`, `htie` and the other fields of `Singularity.ZeroDistanceData` are not proved here. -/
theorem exists_dominantIndex_one_of_descent_of_artinSchreier {E Ω ιE : Type*} [Field E]
    [Field Ω] [Algebra E M] [Algebra M Ω] [Algebra E Ω] [IsScalarTower E M Ω] [Fintype ιE]
    [MulArchimedean W.ValueGroup] (hB : GradedPBasis v p x)
    (hL : ImmediateOver v wN) (hNM : ∀ y : N, W.valuation (algebraMap N M y) = wN y)
    {V : G → AddSubmonoid M} (hV : IsValueGrading W.valuation V)
    (hV0 : ∀ y : N, algebraMap N M y ∈ V 0)
    (hT : IsTranscendentalPseudoLimit W c (algebraMap N M t)) (hℓ0 : ℓ ≠ 0)
    (hℓ : ∀ a : K, ℓ ≤ W.valuation (algebraMap N M t - algebraMap K M a)) {cE : ℕ → E}
    (hTE : IsTranscendentalPseudoLimit W cE (algebraMap N M t))
    (hℓE : ∀ e : E, ℓ ≤ W.valuation (algebraMap N M t - algebraMap E M e)) {Rep : Set N[X]}
    (hRep : ∀ f ∈ Rep, ∃ g : K[X], f = g.map (algebraMap K N))
    (hpos : ∀ f ∈ Rep, ¬ ∀ j, 1 ≤ j → endpointWeight wN t ℓ f j < 1)
    (hpeel : ∀ f ∈ Rep, ∀ (b : ℕ) (δ : K), artinSchreierPeel p b (algebraMap K N δ) f ∈ Rep)
    (h2b : ∀ f ∈ Rep, ∀ J, 2 ≤ J → (∀ j, 1 ≤ j → endpointWeight wN t ℓ f j ≤ 1) →
      endpointWeight wN t ℓ f J = 1 → (∀ j, J < j → endpointWeight wN t ℓ f j < 1) →
      ∃ y : K, wN ((hasseDeriv J f).eval t) = v y ^ p)
    {f₀ : N[X]} (hf₀Rep : f₀ ∈ Rep) {S : Finset G} (hS : (0 : G) ∉ S)
    {C : G → M[X]} (hC : ∀ a ∈ S, ∀ n, (C a).coeff n ∈ V a) {FE : E[X]}
    (hf₀ : f₀.map (algebraMap N M) = FE.map (algebraMap E M) + ∑ a ∈ S, (C a ^ p - C a))
    {a₀ : E} (hF₀ : IsLinearlyDominant W.valuation (algebraMap N M t)
      (W.valuation (algebraMap N M t - algebraMap E M a₀)) (FE.map (algebraMap E M)))
    (hm : 1 ≤ endpointWeight W.valuation (algebraMap N M t) ℓ (FE.map (algebraMap E M)) 1)
    {D : G → E[X]} (hD : ∀ a ∈ S, C a = (D a).map (algebraMap E M))
    {vE : Valuation E W.ValueGroup} {wΩ : Valuation Ω W.ValueGroup} {xE : ιE → E}
    (hBE : GradedPBasis vE p xE) (hLE : ImmediateOver vE wΩ)
    (hMΩ : ∀ y : M, wΩ (algebraMap M Ω y) = W.valuation y) {VΩ : G → AddSubmonoid Ω}
    (hVΩ : IsValueGrading wΩ VΩ) (hVVΩ : ∀ a, ∀ y ∈ V a, algebraMap M Ω y ∈ VΩ a)
    (hE : ∀ e : E, ∃ U : Finset G, ∃ d : G → E,
      e = ∑ a ∈ U, d a ∧ ∀ a ∈ U, algebraMap E M (d a) ∈ V a)
    {θ : Ω} (hθ0 : θ ∈ VΩ 0) (hθ : θ ^ p - θ = algebraMap M Ω (algebraMap N M (f₀.eval t)))
    (htie : ∀ J, 2 ≤ J →
      (∀ j, 1 ≤ j → endpointWeight wN t ℓ f₀ j ≤ endpointWeight wN t ℓ f₀ 1) →
      endpointWeight wN t ℓ f₀ J = endpointWeight wN t ℓ f₀ 1 →
      ∃ y ∈ V 0, wN ((hasseDeriv J f₀).eval t) = W.valuation y ^ p) :
    ∃ g ∈ Rep, IsLinearlyDominant wN t ℓ g ∧ 1 ≤ endpointWeight wN t ℓ g 1 := by
  have : CharP M p := charP_of_injective_algebraMap (algebraMap K M).injective p
  refine exists_dominantIndex_one_of_descent_of_transcendental hB hL hNM hV hV0 hT hℓ0 hℓ hRep
    hpos hpeel h2b hf₀Rep hS hC hf₀ (isLinearlyDominant_of_le W.valuation hF₀ hℓ0 (hℓE a₀)) hm
    (fun a ha i hi => ?_) htie
  rw [hD a ha]
  exact hTE.endpointWeight_pow_le_of_artinSchreierCut hℓE FE hF₀ hm (D a)
    (Fact.out : p.Prime).ne_zero
    (fun r hr hc => exists_valuation_aeval_sub_lt_of_artinSchreier hBE hLE hMΩ hV hV0 hVΩ hVVΩ
      hE hS hC hD hf₀ hθ0 hθ hr hc ha) hi

end Descent

end Singularity
