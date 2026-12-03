/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T9Kaplansky
import Singularity.Valuation.T1HenselizationDense

/-!
# Transcendental type over `E` and over the henselization

This file is part of the Lean work on Target T9 (milestone S13, issue #677). It is box F2 of the proof tree of #677. It proves Volume 9, Lemma 3.58.5, part 3 of the handbook: a pseudo Cauchy sequence in `E` with the limit `t` is of transcendental type over `E` if and only if it is of transcendental type over the henselization `E^h`. This is the last claim of Theorem 3.58.7.

Let `E ⊆ L` be fields, let `W` be a valuation subring of `L`, and let `H` be an intermediate field of `L/E`. The general result asks two things of `H`. The field `H` is algebraic over `E`, and `E` is dense in `H`: each `z ∈ H` is a limit of elements of `E` (`Singularity.IsValuationLimit`). For the henselization, `L` is an algebraically closed field `Ω`, and `H` is the henselization `Singularity.henselizationOver W` of `E` in `Ω`. It is dense when the valuation has rank one (`Singularity.henselizationOver_le_valuationClosure`).

The valuations are multiplicative, as in the other files of the repository.

## Main results

* `Singularity.T9Henselization.isTranscendentalPseudoLimit_of_dense`: if `t` is a limit of a pseudo Cauchy sequence `c` in `E` of transcendental type, then `c` is also a pseudo Cauchy sequence in `H` of transcendental type with the limit `t`. For each `g ∈ H[X]` the value `v(g(c n))` is eventually `v(g(t))`.
* `Singularity.T9Henselization.isTranscendentalType_iff_of_dense`: for a limit `t` of the pseudo Cauchy sequence `c`, the sequence `c` is of transcendental type over `E` if and only if it is of transcendental type over `H`.
* `Singularity.T9Henselization.isTranscendentalType_henselization_iff` (F2): the same for the henselization `E^h` of `E` in an algebraically closed field `Ω`, when the valuation of `Ω` has rank one over a subfield `K` with `Ω/K` algebraic. In the handbook, `K` is the field `L` of rank one, and `Ω` is an algebraic closure of `L^h`.

## The proof

The proof is shorter than the proof of the handbook. It does not use the approximation types of Lemma 3.58.5, parts 1 and 2. Let `g ∈ H[X]` be nonzero.

1. The element `t` is transcendental over `E`, and `H` is algebraic over `E`. So `t` is transcendental over `H`, and `g(t) ≠ 0`.
2. Let `b` be an element with `v(t) ≤ v(b)` and `v(c n) ≤ v(b)` for each `n`. Take `b = t` or `b = t - c 0`. By density, choose `e_j ∈ E` with `v(a_j - e_j) v(b)^j < v(g(t))` for each coefficient `a_j` of `g`, and put `g' = ∑ e_j X^j ∈ E[X]`. Then `v(g(x) - g'(x)) < v(g(t))` for `x = t` and for `x = c n`.
3. So `v(g'(t)) = v(g(t))`. By Kaplansky's lemma over `E` (`Singularity.T9Kaplansky.exists_valuation_eval_eq_aeval`), the value `v(g'(c n))` is eventually `v(g'(t)) = v(g(t))`. Then `v(g(c n)) = v(g(t))` eventually.

## References

* The handbook, Volume 9, Section 3.58 (the step of transcendental type), Lemma 3.58.5 and Theorem 3.58.7, and Lemma 4.5.1 for the density of a field of rank one in its henselization.
-/

open Finset Polynomial

namespace Singularity

namespace T9Henselization

variable {E L : Type*} [Field E] [Field L] [Algebra E L] {W : ValuationSubring L} {c : ℕ → E}
  {t : L}

/-- **A common bound.** Let `t` be a limit of a pseudo Cauchy sequence `c` in `E` of transcendental type. There is `b ≠ 0` with `v(t) ≤ v(b)` and `v(c n) ≤ v(b)` for each `n`. -/
theorem exists_bound (h : IsTranscendentalPseudoLimit W c t) :
    ∃ b : L, b ≠ 0 ∧ W.valuation t ≤ W.valuation b ∧
      ∀ n, W.valuation (algebraMap E L (c n)) ≤ W.valuation b := by
  have hc : ∀ n, W.valuation (algebraMap E L (c n)) ≤
      max (W.valuation t) (W.valuation (t - algebraMap E L (c 0))) := fun n => by
    rw [show algebraMap E L (c n) = t - (t - algebraMap E L (c n)) by ring]
    exact (Valuation.map_sub _ _ _).trans
      (max_le_max le_rfl (h.strictAnti.antitone (Nat.zero_le n)))
  have h0 : W.valuation (t - algebraMap E L (c 0)) ≠ 0 := h.valuation_sub_ne_zero (c 0)
  rcases le_total (W.valuation (t - algebraMap E L (c 0))) (W.valuation t) with hle | hle
  · refine ⟨t, fun ht => h0 ?_, le_rfl, fun n => (hc n).trans (max_le le_rfl hle)⟩
    exact le_antisymm (hle.trans_eq (by rw [ht, map_zero])) zero_le
  · exact ⟨_, fun h' => h0 (by rw [h', map_zero]), hle, fun n => (hc n).trans (max_le hle le_rfl)⟩

variable (H : IntermediateField E L)

/-- **A close polynomial over `E`.** Let `g ∈ H[X]`, `e : ℕ → E` and `b ∈ L`, and let `δ ≠ 0` with `v(a_j - e_j) v(b)^j < δ` for each coefficient `a_j` of `g`, `j ≤ deg g`. Put `g' = ∑_{j ≤ deg g} e_j X^j`. Then `v(g(x) - g'(x)) < δ` for each `x ∈ L` with `v(x) ≤ v(b)`. -/
theorem valuation_aeval_sub_lt (g : H[X]) (e : ℕ → E) {b x : L} {δ : W.ValueGroup} (hδ : δ ≠ 0)
    (he : ∀ j ∈ range (g.natDegree + 1),
      W.valuation ((g.coeff j : L) - algebraMap E L (e j)) * W.valuation b ^ j < δ)
    (hx : W.valuation x ≤ W.valuation b) :
    W.valuation (aeval x g - aeval x (∑ j ∈ range (g.natDegree + 1), C (e j) * X ^ j)) < δ := by
  have hsum : aeval x g - aeval x (∑ j ∈ range (g.natDegree + 1), C (e j) * X ^ j) =
      ∑ j ∈ range (g.natDegree + 1), ((g.coeff j : L) - algebraMap E L (e j)) * x ^ j := by
    rw [aeval_eq_sum_range, map_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, map_mul, map_pow, aeval_C, aeval_X, sub_mul]
    rfl
  rw [hsum]
  refine Valuation.map_sum_lt _ hδ fun j hj => lt_of_le_of_lt ?_ (he j hj)
  rw [Valuation.map_mul, Valuation.map_pow]
  exact mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hx j)

variable [Algebra.IsAlgebraic E H]

/-- **The value at the elements `c n` is eventually the value at `t`, over `H`.** Let `t` be a limit of a pseudo Cauchy sequence `c` in `E` of transcendental type, let `H` be algebraic over `E`, and let `E` be dense in `H`. For each nonzero `g ∈ H[X]`, the value `v(g(c n))` is eventually `v(g(t))`, and this value is not `0`. -/
theorem exists_valuation_aeval_eq_of_dense (h : IsTranscendentalPseudoLimit W c t)
    (hd : ∀ z ∈ H, IsValuationLimit E W z) {g : H[X]} (hg : g ≠ 0) :
    W.valuation (aeval t g) ≠ 0 ∧ ∃ N, ∀ n, N ≤ n →
      W.valuation (aeval (algebraMap E L (c n)) g) = W.valuation (aeval t g) := by
  classical
  have ht : Transcendental H t := h.transcendental.extendScalars H
  have hgt : aeval t g ≠ 0 := fun h0 => ht ⟨g, hg, h0⟩
  have hδ : W.valuation (aeval t g) ≠ 0 := by rwa [Ne, Valuation.zero_iff]
  refine ⟨hδ, ?_⟩
  obtain ⟨b, hb0, htb, hcb⟩ := exists_bound h
  have hbj : ∀ j : ℕ, aeval t g / b ^ j ≠ 0 := fun j => div_ne_zero hgt (pow_ne_zero j hb0)
  choose e he using fun j => hd (g.coeff j : L) (g.coeff j).2 (aeval t g / b ^ j) (hbj j)
  have he' : ∀ j ∈ range (g.natDegree + 1),
      W.valuation ((g.coeff j : L) - algebraMap E L (e j)) * W.valuation b ^ j <
        W.valuation (aeval t g) := fun j _ => by
    have hpos : 0 < W.valuation b ^ j :=
      zero_lt_iff.mpr (pow_ne_zero j ((Valuation.ne_zero_iff _).mpr hb0))
    calc W.valuation ((g.coeff j : L) - algebraMap E L (e j)) * W.valuation b ^ j
        < W.valuation (aeval t g / b ^ j) * W.valuation b ^ j := mul_lt_mul_of_pos_right (he j) hpos
      _ = W.valuation (aeval t g) := by
        rw [map_div₀, map_pow, div_mul_cancel₀ _ hpos.ne']
  set g' : E[X] := ∑ j ∈ range (g.natDegree + 1), C (e j) * X ^ j
  have hclose : ∀ x : L, W.valuation x ≤ W.valuation b →
      W.valuation (aeval x g - aeval x g') < W.valuation (aeval t g) := fun x hx =>
    valuation_aeval_sub_lt H g e hδ he' hx
  -- The value of `g'(t)` is the value of `g(t)`.
  have hg't : W.valuation (aeval t g') = W.valuation (aeval t g) := by
    rw [show aeval t g' = aeval t g - (aeval t g - aeval t g') by ring]
    exact Valuation.map_sub_eq_of_lt_left _ (hclose t htb)
  obtain ⟨N, hN⟩ := T9Kaplansky.exists_valuation_eval_eq_aeval h g'
  refine ⟨N, fun n hn => ?_⟩
  set x := algebraMap E L (c n)
  have hx : W.valuation (aeval x g') = W.valuation (aeval t g) := by
    rw [aeval_algebraMap_apply_eq_algebraMap_eval, hN n hn, hg't]
  rw [show aeval x g = aeval x g' + (aeval x g - aeval x g') by ring,
    Valuation.map_add_eq_of_lt_left _ (by rw [hx]; exact hclose x (hcb n)), hx]

/-- **Transcendental type over a dense algebraic extension.** Let `t` be a limit of a pseudo Cauchy sequence `c` in `E` of transcendental type. Let `H` be an intermediate field of `L/E` that is algebraic over `E`, with `E` dense in `H`. Then `t` is a limit of the pseudo Cauchy sequence `c` in `H`, and this sequence is of transcendental type over `H`. -/
theorem isTranscendentalPseudoLimit_of_dense (h : IsTranscendentalPseudoLimit W c t)
    (hd : ∀ z ∈ H, IsValuationLimit E W z) :
    IsTranscendentalPseudoLimit W (fun n => algebraMap E H (c n)) t := by
  have hmap : ∀ x : E, algebraMap H L (algebraMap E H x) = algebraMap E L x := fun x =>
    (IsScalarTower.algebraMap_apply E H L x).symm
  refine ⟨?_, ?_, fun g => ?_⟩
  · simpa only [hmap] using h.pseudoCauchy
  · simpa only [hmap] using h.pseudoLimit
  · rcases eq_or_ne g 0 with rfl | hg
    · exact ⟨0, fun n _ => by simp⟩
    obtain ⟨-, N, hN⟩ := exists_valuation_aeval_eq_of_dense H h hd hg
    refine ⟨N, fun n hn => ?_⟩
    rw [← aeval_algebraMap_apply_eq_algebraMap_eval, ← aeval_algebraMap_apply_eq_algebraMap_eval,
      hmap, hmap, hN n hn, hN N le_rfl]

omit [Algebra.IsAlgebraic E H] in
/-- **Transcendental type over `H` gives transcendental type over `E`.** This is the clear direction: each polynomial over `E` is a polynomial over `H`. -/
theorem isTranscendentalType_of_map (htt : IsTranscendentalType W (fun n => algebraMap E H (c n))) :
    IsTranscendentalType W c := fun f => by
  obtain ⟨N, hN⟩ := htt (f.map (algebraMap E H))
  refine ⟨N, fun n hn => ?_⟩
  have hev : ∀ m, algebraMap H L ((f.map (algebraMap E H)).eval (algebraMap E H (c m))) =
      algebraMap E L (f.eval (c m)) := fun m => by
    rw [eval_map_algebraMap, aeval_algebraMap_apply_eq_algebraMap_eval,
      ← IsScalarTower.algebraMap_apply]
  have := hN n hn
  rwa [hev, hev] at this

/-- **Transcendental type over `E` and over `H`.** Let `t` be a limit of the pseudo Cauchy sequence `c` in `E`. Let `H` be an intermediate field of `L/E` that is algebraic over `E`, with `E` dense in `H`. Then `c` is of transcendental type over `E` if and only if it is of transcendental type over `H`. -/
theorem isTranscendentalType_iff_of_dense
    (hcs : IsPseudoCauchySeq W (fun n => algebraMap E L (c n)))
    (hlim : IsPseudoLimit W (fun n => algebraMap E L (c n)) t)
    (hd : ∀ z ∈ H, IsValuationLimit E W z) :
    IsTranscendentalType W c ↔ IsTranscendentalType W (fun n => algebraMap E H (c n)) :=
  ⟨fun htt => (isTranscendentalPseudoLimit_of_dense H ⟨hcs, hlim, htt⟩ hd).transcendentalType,
    isTranscendentalType_of_map H⟩

section Henselization

variable {Ω : Type*} [Field Ω] [Algebra E Ω]

/-- The henselization `Singularity.henselizationOver W` of `E` in `Ω` is algebraic over `E`, because it is in the separable closure of `E` in `Ω`. -/
theorem isAlgebraic_henselizationOver (W : ValuationSubring Ω) :
    Algebra.IsAlgebraic E (henselizationOver (F := E) W) :=
  ⟨fun x => IntermediateField.isAlgebraic_iff.mpr
    (mem_separableClosure_iff.mp (henselizationOver_le_separableClosure W x.2)).isIntegral.isAlgebraic⟩

/-- **Transcendental type over `E` and over `E^h`** (box F2, Volume 9, Lemma 3.58.5, part 3, and Theorem 3.58.7 of the handbook). Let `Ω` be an algebraically closed field with a valuation subring `W`, and let `K ⊆ Ω` be a subfield with `Ω/K` algebraic, such that `W ∩ K` has dimension 1 (rank one). Let `E ⊆ Ω` be a field, and let `E^h` be the henselization `Singularity.henselizationOver W` of `E` in `Ω`. Let `t ∈ Ω` be a limit of the pseudo Cauchy sequence `c` in `E`. Then `c` is of transcendental type over `E` if and only if it is of transcendental type over `E^h`.

In the handbook, `K` is the field `L` of rank one with `E ⊆ L` and `t ∈ L`, and `Ω` is an algebraic closure of a henselization `L^h`. Then `E^h` is the henselization of `E` inside `L^h`. -/
theorem isTranscendentalType_henselization_iff [IsAlgClosed Ω] {K : Type*} [Field K] [Algebra K Ω]
    [Algebra.IsAlgebraic K Ω] (W : ValuationSubring Ω)
    (hdim : ringKrullDim (W.comap (algebraMap K Ω)) = 1) {c : ℕ → E} {t : Ω}
    (hcs : IsPseudoCauchySeq W (fun n => algebraMap E Ω (c n)))
    (hlim : IsPseudoLimit W (fun n => algebraMap E Ω (c n)) t) :
    IsTranscendentalType W c ↔
      IsTranscendentalType W (fun n => algebraMap E (henselizationOver (F := E) W) (c n)) := by
  have harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y :=
    fun e y he hy => exists_valuation_pow_lt_of_comap_eq rfl hdim he hy
  have := isAlgebraic_henselizationOver (E := E) W
  exact isTranscendentalType_iff_of_dense _ hcs hlim fun z hz =>
    henselizationOver_le_valuationClosure (F := E) W harch hz

end Henselization

end T9Henselization

end Singularity
