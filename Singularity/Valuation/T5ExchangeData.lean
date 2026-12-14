/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5ExchangeTransType
import Singularity.Valuation.T5Data
import Singularity.Valuation.T1MonomialAlgMax
import Singularity.Valuation.T4TaylorBound

/-!
# An exchange of Target T5 has at most one step in the data of Target T5

This file is part of the Lean work on Target T5 (milestone S13, issue #678), block (a) of box G8. It proves Volume 9, Corollary 9.5.59, part 1, and Proposition 9.5.57, part 2, of the handbook in the data of Target T5 (`Singularity.T5Data`). The results of `Singularity/Valuation/T5ExchangeTransType.lean` take two hypotheses. This file proves both of them from the data.

The notation is the notation of `Singularity/Valuation/T5ExchangeStep.lean` and `Singularity/Valuation/T5Data.lean`. The field `K₀ = k(x)` is `T5Data.baseField k x`, and the field `F = k(x, t₁, t₂)` is `T5Data.secondField k x t₁ t₂`. The henselization `F^h` is `Singularity.henselization W.valuation F`, and `K₀^h` is `Singularity.henselization W.valuation K₀`. All of them are intermediate fields of `Ω` over `k`.

1. **The henselization of `K₀` is algebraically maximal** (`isAlgebraicallyMaximalIn_henselization_baseField`, Volume 5, Corollary 4.5.6, and Volume 9, Section 3.55, fact (M1)). The data makes the valuation trivial on `k`, the values real, and the values of `x` independent. Real values make the value group archimedean (`Singularity.T4TaylorBound.mulArchimedean_of_forall_pow_lt`). The constants have the value `1` (`Singularity.T5Bridge.valuation_algebraMap_eq_one`). Independent values are free values (`Singularity.HasFreeValues`), because a Laurent monomial is a product of powers. The elements `x` are algebraically independent (`T5Data.algebraicIndependent`). So `Singularity.isAlgebraicallyMaximalIn_henselization_of_hasFreeValues` applies. It needs `k` algebraically closed of characteristic `p` for a prime `p`.
2. **The field `F^h` of an exchange** (`eq_henselization_of_isExchange`). An exchange from the start `(t₁ - d₁, t₂ - d₂)` with `d₁, d₂ ∈ K₀` has a field `Fh` that is a henselization of `K₀(t₁ - d₁) K₀(t₂ - d₂)`. This compositum is `F` (`sup_genField_sub_eq`). The henselization in `Ω` is unique, so `Fh = F^h`. Then `Fh` is immediate over `K₀` (`isImmediateOver_of_isExchange`, Lemma 9.1.2, part 2, which is `T5Data.isImmediateOver_henselization`).
3. **Corollary 9.5.59, part 1** (`exchange_le_one`, `exchange_not_isStep`, `exchange_stops`). Points 1 and 2 give the hypotheses `hmax` and `hFh` of `Singularity.T5ExchangeTransType.IsExchange.le_one_of_isImmediateOver` and its companions.
4. **Proposition 9.5.57, part 2** (`exists_isTranscendentalPseudoLimit_of_isStep`, `exists_isTranscendentalPseudoLimit_of_isExchange`, `exists_lowerBounds_image_eq_of_isStep`, `lowerBounds_image_eq_of_isExchangeStep`). The element of a step with the field `F^h` is a limit of a pseudo Cauchy sequence in `K₀` of transcendental type, and the distance identity `dist(b, K₀) = d dist(e, K₀)` holds.

## Main results

* `isAlgebraicallyMaximalIn_henselization_baseField`: Volume 5, Corollary 4.5.6, for `K₀ = k(x)`.
* `sup_genField_sub_eq`, `eq_henselization_of_isExchange` and `isImmediateOver_of_isExchange`: the field `F^h` of an exchange is the field `F^h` of the data, and it is immediate over `K₀` (Lemma 9.1.2, part 2).
* `exchange_le_one`, `exchange_not_isStep` and `exchange_stops`: Corollary 9.5.59, part 1.
* `exists_isTranscendentalPseudoLimit_of_isStep`, `exists_isTranscendentalPseudoLimit_of_isExchange`, `exists_lowerBounds_image_eq_of_isStep` and `lowerBounds_image_eq_of_isExchangeStep`: Proposition 9.5.57, part 2.

## The hypotheses

The results take the data `T5Data k W x t₁ t₂`, an algebraically closed field `Ω`, and a field `k` that is algebraically closed of characteristic `p` for a prime `p`. The handbook assumes these facts on `k` in Volume 9, Definition 9.1.1. The structure `Singularity.T5Data` does not contain them, so the theorems state them. The exchange has the elements `t₁` and `t₂` of the data. For one step, the field `Fh` is `F^h`. The form for an exchange step (`lowerBounds_image_eq_of_isExchangeStep`) also asks that the element `t` is transcendental over `K₀` and lies in `F^h`. A step from a pointed state gives these two facts.

## What is not proved

* Proposition 9.5.57, part 3, Corollary 9.5.59, parts 2 and 3, box G8, Target T5 and `Res(p, 4)` stay open.

## References

* The handbook, Volume 9, Definition 9.1.1, Lemma 9.1.2, Proposition 9.5.57 and Corollary 9.5.59.
* The handbook, Volume 5, Corollary 4.5.6, and Volume 9, Section 3.55, fact (M1).
* The plan of Target T5 (issue #678): block (a) of box G8.
-/

open Polynomial IntermediateField

namespace Singularity

namespace T5Data

open T5ExchangeStep

/-! ### The henselization of `K₀` -/

section AlgMax

variable {k Ω : Type*} [Field k] [IsAlgClosed k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω]
  {W : ValuationSubring Ω} {m : ℕ} {x : Fin m → Ω} {t₁ t₂ : Ω}

/-- **The henselization of `K₀` is algebraically maximal** (Volume 5, Corollary 4.5.6, and Volume 9, Section 3.55, fact (M1)). Let `k` be algebraically closed of characteristic `p` for a prime `p`, and let `Ω` be algebraically closed. In the data of Target T5, the henselization of `K₀ = k(x)` in `Ω` is algebraically maximal. The real values make the value group archimedean, the valuation is trivial on `k`, and the independent values of `x` are free values. So `Singularity.isAlgebraicallyMaximalIn_henselization_of_hasFreeValues` applies. -/
theorem isAlgebraicallyMaximalIn_henselization_baseField (p : ℕ) [Fact p.Prime] [CharP k p]
    (hD : T5Data k W x t₁ t₂) :
    IsAlgebraicallyMaximalIn (henselization W.valuation (baseField k x)) W.valuation := by
  have : MulArchimedean W.ValueGroupˣ :=
    T4TaylorBound.mulArchimedean_of_forall_pow_lt W hD.isRealValued.exists_pow_lt
  exact isAlgebraicallyMaximalIn_henselization_of_hasFreeValues p
    (fun _ hc => T5Bridge.valuation_algebraMap_eq_one hD.mem hc) hD.algebraicIndependent
    (fun a ha => hD.isValueIndependent.2 a ha)

end AlgMax

/-! ### The field `F^h` of an exchange -/

section Field

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] {W : ValuationSubring Ω} {m : ℕ}
  {x : Fin m → Ω} {t₁ t₂ : Ω}

/-- **The compositum of a start** (Volume 9, Definition 9.5.51, part 1). For `d₁, d₂ ∈ K₀`, the compositum of `K₀(t₁ - d₁)` and `K₀(t₂ - d₂)` is `F = k(x, t₁, t₂)`. -/
theorem sup_genField_sub_eq {d₁ d₂ : Ω} (hd₁ : d₁ ∈ baseField k x) (hd₂ : d₂ ∈ baseField k x) :
    genField (baseField k x) (t₁ - d₁) ⊔ genField (baseField k x) (t₂ - d₂) =
      secondField k x t₁ t₂ := by
  have hself : ∀ b : Ω, b ∈ genField (baseField k x) b := fun b =>
    (mem_restrictScalars _).2 (mem_adjoin_simple_self _ b)
  have h₁ : t₁ ∈ secondField k x t₁ t₂ :=
    subset_adjoin k _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have h₂ : t₂ ∈ secondField k x t₁ t₂ := subset_adjoin k _ (Set.mem_insert _ _)
  refine le_antisymm (sup_le ?_ ?_) ?_
  · exact genField_le baseField_le_secondField (sub_mem h₁ (baseField_le_secondField hd₁))
  · exact genField_le baseField_le_secondField (sub_mem h₂ (baseField_le_secondField hd₂))
  · refine adjoin_le_iff.2 ?_
    rintro z (rfl | rfl | ⟨i, rfl⟩)
    · have h := add_mem (hself (z - d₂)) (le_genField _ _ hd₂)
      rw [sub_add_cancel] at h
      exact (le_sup_right : _ ≤ genField (baseField k x) (t₁ - d₁) ⊔ _) h
    · have h := add_mem (hself (z - d₁)) (le_genField _ _ hd₁)
      rw [sub_add_cancel] at h
      exact (le_sup_left : _ ≤ _ ⊔ genField (baseField k x) (t₂ - d₂)) h
    · have h : x i ∈ genField (baseField k x) (t₁ - d₁) :=
        le_genField _ _ (subset_adjoin k _ ⟨i, rfl⟩)
      exact (le_sup_left : _ ≤ _ ⊔ genField (baseField k x) (t₂ - d₂)) h

variable [IsAlgClosed Ω] {Fh : IntermediateField k Ω} {r : ℕ∞} {side : ℕ → Side} {u v : ℕ → Ω}

/-- **The field `F^h` of an exchange** (Volume 9, Definition 9.5.51, part 1). Let `Ω` be algebraically closed. If an exchange over `K₀ = k(x)` with the elements `t₁` and `t₂` has the field `Fh`, then `Fh` is the henselization `F^h` of `F = k(x, t₁, t₂)` in `Ω`. The start is a pointed state `(t₁ - d₁, t₂ - d₂)` with `d₁, d₂ ∈ K₀`. So `Fh` is a henselization of `F` (`sup_genField_sub_eq`), and the henselization in `Ω` is unique. -/
theorem eq_henselization_of_isExchange
    (hx : IsExchange W (baseField k x) Fh t₁ t₂ r side u v) :
    Fh = henselization W.valuation (secondField k x t₁ t₂) := by
  obtain ⟨hp, d₁, hd₁, d₂, hd₂, hu, hv⟩ := hx.start
  have h := hp.isHenselizationIn
  rw [hu, hv, sup_genField_sub_eq hd₁ hd₂] at h
  exact ((henselization_eq_iff W.valuation _ _).2 h).symm

/-- **The field `F^h` of an exchange is immediate over `K₀`** (Volume 9, Lemma 9.1.2, part 2). Let `Ω` be algebraically closed. In the data of Target T5, the field `Fh` of an exchange over `K₀` with the elements `t₁` and `t₂` is immediate over `K₀`. By `eq_henselization_of_isExchange`, `Fh = F^h`, and `T5Data.isImmediateOver_henselization` applies. -/
theorem isImmediateOver_of_isExchange (hD : T5Data k W x t₁ t₂)
    (hx : IsExchange W (baseField k x) Fh t₁ t₂ r side u v) :
    IsImmediateOver W (baseField k x) Fh := by
  rw [eq_henselization_of_isExchange hx]
  exact hD.isImmediateOver_henselization

end Field

/-! ### Corollary 9.5.59, part 1, and Proposition 9.5.57, part 2 -/

section Exchange

variable {k Ω : Type*} [Field k] [IsAlgClosed k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω]
  {W : ValuationSubring Ω} {m : ℕ} {x : Fin m → Ω} {t₁ t₂ : Ω} {Fh : IntermediateField k Ω}
  {r : ℕ∞} {side : ℕ → Side} {u v : ℕ → Ω}

/-- **Every exchange has at most one step** (Volume 9, Corollary 9.5.59, part 1). Let `k` be algebraically closed of characteristic `p` for a prime `p`, and let `Ω` be algebraically closed. In the data of Target T5, each exchange over `K₀ = k(x)` with the elements `t₁` and `t₂` has at most one step: `r ≤ 1`. The hypothesis `hmax` is `isAlgebraicallyMaximalIn_henselization_baseField` (Volume 5, Corollary 4.5.6), and the hypothesis `hFh` is `isImmediateOver_of_isExchange` (Lemma 9.1.2, part 2). -/
theorem exchange_le_one (p : ℕ) [Fact p.Prime] [CharP k p] (hD : T5Data k W x t₁ t₂)
    (hx : IsExchange W (baseField k x) Fh t₁ t₂ r side u v) : r ≤ 1 :=
  T5ExchangeTransType.IsExchange.le_one_of_isImmediateOver hx
    (isAlgebraicallyMaximalIn_henselization_baseField p hD) (isImmediateOver_of_isExchange hD hx)

/-- **No step after the first** (Volume 9, Corollary 9.5.59, part 1). Let `k` be algebraically closed of characteristic `p` for a prime `p`, and let `Ω` be algebraically closed. In the data of Target T5, let an exchange over `K₀` with the elements `t₁` and `t₂` have at least one step. Then no exchange step on any side starts at the pointed state `(u 1, v 1)`. The hypotheses `hmax` and `hFh` come from Volume 5, Corollary 4.5.6, and Lemma 9.1.2, part 2. -/
theorem exchange_not_isStep (p : ℕ) [Fact p.Prime] [CharP k p] (hD : T5Data k W x t₁ t₂)
    (hx : IsExchange W (baseField k x) Fh t₁ t₂ r side u v) (hr : 1 ≤ r) (s : Side)
    (u' v' : Ω) : ¬ IsStep W (baseField k x) Fh s (u 1) (v 1) u' v' :=
  T5ExchangeTransType.IsExchange.not_isStep_of_isImmediateOver hx hr
    (isAlgebraicallyMaximalIn_henselization_baseField p hD) (isImmediateOver_of_isExchange hD hx)
    s u' v'

/-- **An exchange with one step stops** (Volume 9, Corollary 9.5.59, part 1). Let `k` be algebraically closed of characteristic `p` for a prime `p`, and let `Ω` be algebraically closed. In the data of Target T5, let an exchange over `K₀` with the elements `t₁` and `t₂` have one step. Then no exchange step on the other side starts at its last pointed state. The hypotheses `hmax` and `hFh` come from Volume 5, Corollary 4.5.6, and Lemma 9.1.2, part 2. -/
theorem exchange_stops (p : ℕ) [Fact p.Prime] [CharP k p] (hD : T5Data k W x t₁ t₂)
    (hx : IsExchange W (baseField k x) Fh t₁ t₂ r side u v) (hr : r = 1) :
    Stops W (baseField k x) Fh r side u v :=
  T5ExchangeTransType.IsExchange.stops_of_isImmediateOver hx hr
    (isAlgebraicallyMaximalIn_henselization_baseField p hD) (isImmediateOver_of_isExchange hD hx)

/-- **The transcendental type of the element of a step** (Volume 9, Proposition 9.5.57, part 2, first claim). Let `k` be algebraically closed of characteristic `p` for a prime `p`, and let `Ω` be algebraically closed. In the data of Target T5, let a step on the side `s` from `(u, v)` have the field `F^h`. Then the element of the step is a limit of a pseudo Cauchy sequence in `K₀` of transcendental type. The hypotheses `hmax` and `hFh` come from Volume 5, Corollary 4.5.6, and Lemma 9.1.2, part 2. -/
theorem exists_isTranscendentalPseudoLimit_of_isStep (p : ℕ) [Fact p.Prime] [CharP k p]
    (hD : T5Data k W x t₁ t₂) {s : Side} {u v u' v' : Ω}
    (hs : IsStep W (baseField k x) (henselization W.valuation (secondField k x t₁ t₂)) s u v u' v') :
    ∃ cs : ℕ → baseField k x, IsTranscendentalPseudoLimit W cs (s.element u v) :=
  T5ExchangeTransType.IsStep.exists_isTranscendentalPseudoLimit_of_isImmediateOver hs
    (isAlgebraicallyMaximalIn_henselization_baseField p hD) hD.isImmediateOver_henselization

/-- **The transcendental type of the element of a step of an exchange** (Volume 9, Proposition 9.5.57, part 2, first claim). Let `k` be algebraically closed of characteristic `p` for a prime `p`, and let `Ω` be algebraically closed. In the data of Target T5, let an exchange over `K₀` with the elements `t₁` and `t₂` have the step `n`. Then the element of this step is a limit of a pseudo Cauchy sequence in `K₀` of transcendental type. -/
theorem exists_isTranscendentalPseudoLimit_of_isExchange (p : ℕ) [Fact p.Prime] [CharP k p]
    (hD : T5Data k W x t₁ t₂) (hx : IsExchange W (baseField k x) Fh t₁ t₂ r side u v) {n : ℕ}
    (hn : (n : ℕ∞) < r) :
    ∃ cs : ℕ → baseField k x, IsTranscendentalPseudoLimit W cs ((side n).element (u n) (v n)) := by
  have hs := hx.step n hn
  rw [eq_henselization_of_isExchange hx] at hs
  exact exists_isTranscendentalPseudoLimit_of_isStep p hD hs

/-- **The distance identity of a step** (Volume 9, Proposition 9.5.57, part 2). Let `k` be algebraically closed of characteristic `p` for a prime `p`, and let `Ω` be algebraically closed. In the data of Target T5, let a step on the side `s` from `(u, v)` have the field `F^h`. Then there is `d ≥ 2` such that the set of the values `W.valuation (b - z)` for the base generator `b` and the set of the values `W.valuation (e - z) ^ d` for the element `e`, with `z ∈ K₀`, have the same lower bounds. That is, `dist(b, K₀) = d dist(e, K₀)`. -/
theorem exists_lowerBounds_image_eq_of_isStep (p : ℕ) [Fact p.Prime] [CharP k p]
    (hD : T5Data k W x t₁ t₂) {s : Side} {u v u' v' : Ω}
    (hs : IsStep W (baseField k x) (henselization W.valuation (secondField k x t₁ t₂)) s u v u' v') :
    ∃ d : ℕ, 2 ≤ d ∧
      lowerBounds ((fun z => W.valuation (s.base u v - z)) '' (baseField k x : Set Ω)) =
        lowerBounds ((fun z => W.valuation (s.element u v - z) ^ d) '' (baseField k x : Set Ω)) := by
  have hp : IsPointedState W (baseField k x)
      (henselization W.valuation (secondField k x t₁ t₂)) u v := by
    cases s <;> exact hs.1
  exact T5ExchangeTransType.IsStep.exists_lowerBounds_image_eq hs
    (isAlgebraicallyMaximalIn_henselization_baseField p hD)
    (T5ExchangeTransType.IsPointedState.hasNoBestApprox_element hp
      hD.isImmediateOver_henselization s)

/-- **The distance identity of an exchange step** (Volume 9, Proposition 9.5.57, part 2). Let `k` be algebraically closed of characteristic `p` for a prime `p`, and let `Ω` be algebraically closed. In the data of Target T5, let the conditions of an exchange step hold with the field `F^h`, the base generator `y`, the element `t` and the polynomial `P`. Let `t` be transcendental over `K₀` and lie in `F^h`. Then the set of the values `W.valuation (y - z)` and the set of the values `W.valuation (t - e) ^ deg P`, with `z, e ∈ K₀`, have the same lower bounds. -/
theorem lowerBounds_image_eq_of_isExchangeStep (p : ℕ) [Fact p.Prime] [CharP k p]
    (hD : T5Data k W x t₁ t₂) {y t : Ω} {c : ℕ → Ω} {g : (genField (baseField k x) y)[X]}
    {P : (baseField k x)[X]} {η : Ω}
    (h : IsExchangeStep W (baseField k x) (henselization W.valuation (secondField k x t₁ t₂))
      y t c g P η)
    (ht : Transcendental (baseField k x) t)
    (htF : t ∈ henselization W.valuation (secondField k x t₁ t₂)) :
    lowerBounds ((fun z => W.valuation (y - z)) '' (baseField k x : Set Ω)) =
      lowerBounds ((fun e => W.valuation (t - e) ^ P.natDegree) '' (baseField k x : Set Ω)) := by
  have hnb := T5Isoclinic.hasNoBestApprox_of_isImmediateOver W baseField_le_henselization
    hD.isImmediateOver_henselization htF (T5ExchangeTransType.not_mem_of_transcendental ht)
  obtain ⟨cs, hcs⟩ := T5ExchangeTransType.exists_isTranscendentalPseudoLimit h.settingS.arch
    (isAlgebraicallyMaximalIn_henselization_baseField p hD) ht hnb
  exact T5ExchangeTransType.IsExchangeStep.lowerBounds_image_eq h hcs

end Exchange

end T5Data

end Singularity
