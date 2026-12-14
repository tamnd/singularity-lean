/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T9Family

/-!
# The approximation type over `E` and over the henselization

This file is box D4 of the Lean plan of Target T5 of the milestone HR3 (milestone S13, issue #678). It proves Volume 9, Lemma 3.58.5, parts 1 and 2, of the handbook: in rank one, the approximation type of `t` over `E` is transcendental if and only if the approximation type of `t` over the henselization `E^h` is transcendental. Part 3 of the lemma (the same claim for a pseudo Cauchy sequence) is `Singularity.T9Henselization.isTranscendentalType_henselization_iff`, from the work on Target T9. The file also proves the claim of Lemma 3.58.4, part 1, on the approximation type.

Let `k ⊆ Ω` be fields, let `W` be a valuation subring of `Ω`, let `E` be an intermediate field of `Ω/k`, and let `H` be an intermediate field of `Ω/E`. The general results ask two things of `H`. The field `H` is algebraic over `E`, and `E` is dense in `H`: each `z ∈ H` is a limit of elements of `E` (`Singularity.IsValuationLimit`). For the henselization, `Ω` is algebraically closed, and `H` is the henselization `Singularity.henselizationOver W` of `E` in `Ω`. It is dense when the valuation has rank one (`Singularity.henselizationOver_le_valuationClosure`). The approximation types are those of Volume 9, Definition 3.58.2 (`Singularity.IsAlgebraicApproximationType` and `Singularity.T5Bridge.HasTranscendentalApproximationType`). The valuations are multiplicative.

## The proof

1. **The values** (Lemma 3.58.5, part 1). Let `t ∉ H` and `b ∈ H`. By density take `c ∈ E` with `v(b - c) < v(t - b)`. Then `v(t - c) = v(t - b)`. So the sets `v(t - E)` and `v(t - H)` are the same (`range_valuation_sub_eq`).
2. **From `H` to `E`** (Lemma 3.58.5, part 2, "if"). If the set `v(t - H)` has no smallest element, then `t ∉ H`, because `v(t - t) = 0`. So `v(t - E) = v(t - H)` has no smallest element. Let `f ∈ E[X]`. Its value is fixed on the ball over `H` of some `b₀ ∈ H`. Take `c₀ ∈ E` with `v(t - c₀) = v(t - b₀)`. The ball of `c₀` over `E` is in the ball of `b₀` over `H`, so the value of `f` is fixed on it (`hasTranscendentalApproximationType_of_dense`).
3. **The approximation type of a sequence** (Lemma 3.58.4, part 1). Let `t` be a limit of a pseudo Cauchy sequence `c` in `E` of transcendental type, and let the values `v(t - c n)` be cofinal in `v(t - E)`. Then the approximation type of `t` over `E` is transcendental. The ball claim `Singularity.T9Family.exists_valuation_eval_eq_of_le` gives, for each `f ∈ E[X]`, an index `N` such that `v(f(a)) = v(f(t))` on the ball of `c N` (`hasTranscendentalApproximationType_of_isTranscendentalPseudoLimit`).
4. **From `E` to `H`** (Lemma 3.58.5, part 2, "only if"). Let the value group be archimedean. Box B2 (`Singularity.T5Bridge.exists_isTranscendentalType`) gives a pseudo Cauchy sequence `c` in `E` of transcendental type with the limit `t`, whose values are cofinal in `v(t - E)`. Lemma 3.58.5, part 3 (`Singularity.T9Henselization.isTranscendentalPseudoLimit_of_dense`), shows that `c` is of transcendental type over `H`. The element `t` is transcendental over `E`, so `t ∉ H`, and step 1 shows that the values of `c` are cofinal in `v(t - H)`. Step 3 over `H` ends the proof (`hasTranscendentalApproximationType_of_hasTranscendentalApproximationType`).
5. **The henselization** (`hasTranscendentalApproximationType_henselization_iff`). If `Ω` is algebraically closed and algebraic over a subfield `K` of rank one, then the value group of `W` is archimedean (`mulArchimedean_of_forall_pow_lt`), and the henselization of `E` is algebraic over `E` and dense.

The proof of step 4 is not the proof of the handbook. The handbook takes a polynomial `g ∈ E^h[X]` of least degree whose value is not fixed, and it approximates `g` by a polynomial over `E`. The Lean proof passes through a sequence of transcendental type and uses part 3, which approximates the coefficients in the same way.

## Main results

* `range_valuation_sub_eq`: Lemma 3.58.5, part 1, for a dense extension `H` of `E`.
* `hasTranscendentalApproximationType_of_isTranscendentalPseudoLimit`: Lemma 3.58.4, part 1, the claim on the approximation type.
* `hasTranscendentalApproximationType_of_dense` and `hasTranscendentalApproximationType_of_hasTranscendentalApproximationType`: the two directions of Lemma 3.58.5, part 2.
* `hasTranscendentalApproximationType_iff_of_dense`: Lemma 3.58.5, part 2, for a dense algebraic extension `H` of `E` and an archimedean value group.
* `range_valuation_sub_henselization` and `hasTranscendentalApproximationType_henselization_iff`: box D4, Lemma 3.58.5, parts 1 and 2, for the henselization `E^h`.
* `mulArchimedean_of_forall_pow_lt`: the value group is archimedean if each value `v(e) < 1` has a power below each nonzero value.

## What is not proved

* The file does not prove the claim of Lemma 3.58.4, part 1, that the values of a sequence of transcendental type are cofinal. The results take the cofinality as a hypothesis, or get it from box B2.
* Target T5 is not proved here. The file proves only box D4. The case of algebraic type of Part T5-R (cells 3 and 4) and Part T5-HR stay open.

## References

* The handbook, Volume 9, Section 3.58 (the step of transcendental type), Definition 3.58.2, Lemma 3.58.4 and Lemma 3.58.5, and Lemma 4.5.1 for the density of a field of rank one in its henselization.
* The plan of Target T5 (issue #678): the boxes B2 and D4.
-/

open Polynomial

namespace Singularity

namespace T9ApproximationType

/-! ### An archimedean value group -/

section Archimedean

variable {Ω : Type*} [Field Ω] {W : ValuationSubring Ω}

/-- **An archimedean value group.** If for each `e` with `v(e) < 1` and each `y ≠ 0` some power `v(e) ^ n` is less than `v(y)`, then the value group of `W` is archimedean. This is the form of the rank one condition of `Singularity.exists_valuation_pow_lt_of_comap_eq`. -/
theorem mulArchimedean_of_forall_pow_lt
    (harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y) :
    MulArchimedean W.ValueGroup := by
  refine ⟨fun γ g hg => ?_⟩
  obtain ⟨a, rfl⟩ := W.valuation_surjective γ
  obtain ⟨b, rfl⟩ := W.valuation_surjective g
  rcases eq_or_ne a 0 with rfl | ha
  · exact ⟨0, by simp⟩
  have hb : b ≠ 0 := by
    rintro rfl
    simp at hg
  have hb' : W.valuation b⁻¹ < 1 := by
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ hg
  obtain ⟨n, hn⟩ := harch _ _ hb' (inv_ne_zero ha)
  refine ⟨n, ?_⟩
  rw [map_inv₀, map_inv₀, inv_pow] at hn
  have ha0 : 0 < W.valuation a := zero_lt_iff.2 ((W.valuation.ne_zero_iff).2 ha)
  have hbn : 0 < W.valuation b ^ n := pow_pos (zero_lt_one.trans hg) n
  exact ((inv_lt_inv₀ hbn ha0).1 hn).le

end Archimedean

/-! ### The values (Lemma 3.58.5, part 1) -/

section Values

variable {Ω : Type*} [Field Ω] {W : ValuationSubring Ω}

/-- **A value over a dense field.** Let `b` be a limit of elements of `E`, and let `t ≠ b`. Then there is `c ∈ E` with `v(t - c) = v(t - b)`. Take `c` with `v(b - c) < v(t - b)`. -/
theorem exists_valuation_sub_eq {E : Type*} [Field E] [Algebra E Ω] {b t : Ω}
    (hb : IsValuationLimit E W b) (htb : t ≠ b) :
    ∃ c : E, W.valuation (t - algebraMap E Ω c) = W.valuation (t - b) := by
  obtain ⟨c, hc⟩ := hb (t - b) (sub_ne_zero.2 htb)
  refine ⟨c, ?_⟩
  rw [show t - algebraMap E Ω c = (t - b) + (b - algebraMap E Ω c) by ring]
  exact Valuation.map_add_eq_of_lt_left _ hc

variable {k : Type*} [Field k] [Algebra k Ω] {E : IntermediateField k Ω}

/-- **The values over `E` and over `H`** (Volume 9, Lemma 3.58.5, part 1, of the handbook). Let `H` be an intermediate field of `Ω/E` in which `E` is dense, and let `t ∉ H`. Then the set of the values `v(t - c)` for `c ∈ E` is the set of the values `v(t - b)` for `b ∈ H`. -/
theorem range_valuation_sub_eq (H : IntermediateField E Ω)
    (hd : ∀ z ∈ H, IsValuationLimit E W z) {t : Ω} (ht : t ∉ H) :
    Set.range (fun c : E => W.valuation (t - (c : Ω))) =
      Set.range (fun b : H => W.valuation (t - (b : Ω))) := by
  ext γ
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨algebraMap E H c, rfl⟩
  · rintro ⟨b, rfl⟩
    obtain ⟨c, hc⟩ := exists_valuation_sub_eq (t := t) (hd b b.2) fun h => ht (h ▸ b.2)
    exact ⟨c, hc⟩

end Values

/-! ### The approximation type of a sequence (Lemma 3.58.4, part 1) -/

section Sequence

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] {W : ValuationSubring Ω} {t : Ω}

/-- **A sequence of transcendental type gives a transcendental approximation type** (Volume 9, Lemma 3.58.4, part 1, of the handbook). Let `t` be a limit of a pseudo Cauchy sequence `c` in `E` of transcendental type, and let the values `v(t - c n)` be cofinal in the values `v(t - a)`, `a ∈ E`. Then the approximation type of `t` over `E` is transcendental. For `f ∈ E[X]` the ball claim (`Singularity.T9Family.exists_valuation_eval_eq_of_le`) gives an index `N` with `v(f(a)) = v(f(t))` for each `a` in the ball of `c N`. -/
theorem hasTranscendentalApproximationType_of_isTranscendentalPseudoLimit
    {E : IntermediateField k Ω} {c : ℕ → E} (h : IsTranscendentalPseudoLimit W c t)
    (hcof : ∀ a : E, ∃ n, W.valuation (t - algebraMap E Ω (c n)) <
      W.valuation (t - algebraMap E Ω a)) :
    T5Bridge.HasTranscendentalApproximationType W E t := by
  refine ⟨fun a => ?_, ?_⟩
  · obtain ⟨n, hn⟩ := hcof a
    exact ⟨c n, hn⟩
  · rintro ⟨-, f, hf⟩
    obtain ⟨N, hN⟩ := T9Family.exists_valuation_eval_eq_of_le h f
    obtain ⟨a, a', ha, ha', hne⟩ := hf (c N)
    exact hne ((hN a ha).trans (hN a' ha').symm)

end Sequence

/-! ### The approximation type over `E` and over `H` (Lemma 3.58.5, part 2) -/

section Dense

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] {W : ValuationSubring Ω}
  {E : IntermediateField k Ω} (H : IntermediateField E Ω) {t : Ω}

/-- **From `H` to `E`** (Volume 9, Lemma 3.58.5, part 2, the direction "if", of the handbook). Let `H` be an intermediate field of `Ω/E` in which `E` is dense. If the approximation type of `t` over `H` is transcendental, then the approximation type of `t` over `E` is transcendental. The proof does not use the rank. -/
theorem hasTranscendentalApproximationType_of_dense (hd : ∀ z ∈ H, IsValuationLimit E W z)
    (h : T5Bridge.HasTranscendentalApproximationType W H t) :
    T5Bridge.HasTranscendentalApproximationType W E t := by
  obtain ⟨hbest, hnot⟩ := h
  have ht : t ∉ H := by
    intro htH
    obtain ⟨c, hc⟩ := hbest ⟨t, htH⟩
    rw [sub_self, map_zero] at hc
    exact not_lt_zero hc
  have hval : ∀ b : H, ∃ c : E, W.valuation (t - (c : Ω)) = W.valuation (t - (b : Ω)) :=
    fun b => exists_valuation_sub_eq (t := t) (hd b b.2) fun h => ht (h ▸ b.2)
  have hbestE : ∀ c₀ : E, ∃ c : E, W.valuation (t - (c : Ω)) < W.valuation (t - (c₀ : Ω)) := by
    intro c₀
    obtain ⟨b, hb⟩ := hbest (algebraMap E H c₀)
    obtain ⟨c, hc⟩ := hval b
    exact ⟨c, hc.trans_lt hb⟩
  have hev : ∀ (f : E[X]) (a : E), (((f.map (algebraMap E H)).eval (algebraMap E H a) : H) : Ω) =
      ((f.eval a : E) : Ω) := fun f a => by
    rw [eval_map_algebraMap, aeval_algebraMap_apply_eq_algebraMap_eval]
    rfl
  refine ⟨hbestE, ?_⟩
  rintro ⟨-, f, hf⟩
  refine hnot ⟨hbest, f.map (algebraMap E H), fun b₀ => ?_⟩
  obtain ⟨c₀, hc₀⟩ := hval b₀
  obtain ⟨c, c', hc, hc', hne⟩ := hf c₀
  refine ⟨algebraMap E H c, algebraMap E H c', hc.trans hc₀.le, hc'.trans hc₀.le, ?_⟩
  rwa [hev, hev]

/-- **From `E` to `H`** (Volume 9, Lemma 3.58.5, part 2, the direction "only if", of the handbook). Let the value group be archimedean, and let `H` be an intermediate field of `Ω/E` that is algebraic over `E` and in which `E` is dense. If the approximation type of `t` over `E` is transcendental, then the approximation type of `t` over `H` is transcendental.

Box B2 gives a pseudo Cauchy sequence `c` in `E` of transcendental type with the limit `t`, whose values are cofinal. By Lemma 3.58.5, part 3, the sequence `c` is of transcendental type over `H`. The element `t` is transcendental over `E`, so it is not in `H`, and part 1 shows that the values of `c` are cofinal over `H`. Then Lemma 3.58.4, part 1, over `H` applies. -/
theorem hasTranscendentalApproximationType_of_hasTranscendentalApproximationType
    [MulArchimedean W.ValueGroup] [Algebra.IsAlgebraic E H]
    (hd : ∀ z ∈ H, IsValuationLimit E W z)
    (h : T5Bridge.HasTranscendentalApproximationType W E t) :
    T5Bridge.HasTranscendentalApproximationType W H t := by
  obtain ⟨c, hcs, hlim, -, hcof, htt⟩ := T5Bridge.exists_isTranscendentalType h
  have hT : IsTranscendentalPseudoLimit W c t := ⟨hcs, hlim, htt⟩
  have hTH := T9Henselization.isTranscendentalPseudoLimit_of_dense H hT hd
  have ht : t ∉ H := fun htH =>
    (hT.transcendental.extendScalars H) (isAlgebraic_algebraMap (⟨t, htH⟩ : H))
  refine hasTranscendentalApproximationType_of_isTranscendentalPseudoLimit hTH fun b => ?_
  obtain ⟨a, ha⟩ := exists_valuation_sub_eq (t := t) (hd b b.2) fun h => ht (h ▸ b.2)
  obtain ⟨n, hn⟩ := hcof a
  exact ⟨n, hn.trans_eq ha⟩

/-- **The approximation type over `E` and over `H`** (Volume 9, Lemma 3.58.5, part 2, of the handbook). Let the value group be archimedean, and let `H` be an intermediate field of `Ω/E` that is algebraic over `E` and in which `E` is dense. Then the approximation type of `t` over `E` is transcendental if and only if the approximation type of `t` over `H` is transcendental. -/
theorem hasTranscendentalApproximationType_iff_of_dense [MulArchimedean W.ValueGroup]
    [Algebra.IsAlgebraic E H] (hd : ∀ z ∈ H, IsValuationLimit E W z) :
    T5Bridge.HasTranscendentalApproximationType W E t ↔
      T5Bridge.HasTranscendentalApproximationType W H t :=
  ⟨hasTranscendentalApproximationType_of_hasTranscendentalApproximationType H hd,
    hasTranscendentalApproximationType_of_dense H hd⟩

end Dense

/-! ### The henselization (box D4) -/

section Henselization

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] {K : Type*} [Field K]
  [Algebra K Ω] [Algebra.IsAlgebraic K Ω] (W : ValuationSubring Ω)

/-- **The henselization is dense** (Volume 9, Lemma 4.5.1 of the handbook). Let `Ω` be algebraically closed and algebraic over a subfield `K` on which `W` has rank one. Then the value group of `W` is archimedean, and each element of the henselization `E^h` of `E` in `Ω` is a limit of elements of `E`. -/
theorem mulArchimedean_and_dense (hdim : ringKrullDim (W.comap (algebraMap K Ω)) = 1)
    (E : IntermediateField k Ω) :
    MulArchimedean W.ValueGroup ∧
      ∀ z ∈ henselizationOver (F := E) W, IsValuationLimit E W z := by
  have harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y :=
    fun e y he hy => exists_valuation_pow_lt_of_comap_eq rfl hdim he hy
  exact ⟨mulArchimedean_of_forall_pow_lt harch, fun z hz =>
    henselizationOver_le_valuationClosure (F := E) W harch hz⟩

/-- **The values over `E` and over `E^h`** (box D4, Volume 9, Lemma 3.58.5, part 1, of the handbook). Let `Ω` be algebraically closed and algebraic over a subfield `K` on which `W` has rank one, let `E` be an intermediate field of `Ω/k`, and let `E^h` be the henselization `Singularity.henselizationOver W` of `E` in `Ω`. If `t ∉ E^h`, then the set of the values `v(t - c)` for `c ∈ E` is the set of the values `v(t - b)` for `b ∈ E^h`. -/
theorem range_valuation_sub_henselization (hdim : ringKrullDim (W.comap (algebraMap K Ω)) = 1)
    (E : IntermediateField k Ω) {t : Ω} (ht : t ∉ henselizationOver (F := E) W) :
    Set.range (fun c : E => W.valuation (t - (c : Ω))) =
      Set.range (fun b : henselizationOver (F := E) W => W.valuation (t - (b : Ω))) :=
  range_valuation_sub_eq _ (mulArchimedean_and_dense W hdim E).2 ht

/-- **The transcendental type over `E` and over `E^h`** (box D4, Volume 9, Lemma 3.58.5, part 2, of the handbook). Let `Ω` be algebraically closed and algebraic over a subfield `K` on which `W` has rank one, let `E` be an intermediate field of `Ω/k`, and let `E^h` be the henselization `Singularity.henselizationOver W` of `E` in `Ω`. Then the approximation type of `t` over `E` is transcendental if and only if the approximation type of `t` over `E^h` is transcendental.

In the handbook, `K` is the field `L` of rank one with `E ⊆ L` and `t ∈ L`, and `Ω` is an algebraic closure of a henselization `L^h`. Then `E^h` is the henselization of `E` inside `L^h`. Part 3 of the lemma, for a pseudo Cauchy sequence, is `Singularity.T9Henselization.isTranscendentalType_henselization_iff`. -/
theorem hasTranscendentalApproximationType_henselization_iff
    (hdim : ringKrullDim (W.comap (algebraMap K Ω)) = 1) (E : IntermediateField k Ω) (t : Ω) :
    T5Bridge.HasTranscendentalApproximationType W E t ↔
      T5Bridge.HasTranscendentalApproximationType W (henselizationOver (F := E) W) t := by
  obtain ⟨_, hd⟩ := mulArchimedean_and_dense W hdim E
  have := T9Henselization.isAlgebraic_henselizationOver (E := E) W
  exact hasTranscendentalApproximationType_iff_of_dense _ hd

end Henselization

end T9ApproximationType

end Singularity
