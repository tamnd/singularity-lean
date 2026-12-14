/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.General.G6Defect.Statements
import Mathlib.Algebra.CharP.Lemmas

/-!
# Prime to `p` base change keeps the kind of a step

This file proves Lemma 3.2 and Theorem A(2) of note 33 from a valuation retraction, and from Lemma 3.1 (the normalized trace) as a hypothesis.

* `IsPseudoCauchySeq.valuation_sub_eq`: the gauge of a pseudo Cauchy sequence, `v(c σ - c ρ) = v(c (ρ + 1) - c ρ)` for `ρ < σ`.
* `isPseudoLimit_of_le`: if `v(x - c ρ) ≤ v(c (ρ + 1) - c ρ)` for each `ρ`, then `x` is a limit (Kaplansky 1942, Lemma 1).
* `not_hasLimitIn_of_retraction`: Lemma 3.2 in the abstract form. A valuation retraction from `K'` to `K` sends a limit in `K'` to a limit in `K`.
* `isDependent_iff_of_retraction`: Theorem A(2) in the abstract form, with valuation retractions from `K'` to `K` and from `K'^{1/p}` to `K^{1/p}`.
* `hasValuationRetraction_of_normalizedTrace`: Lemma 3.1 (`NormalizedTraceValuationLe`) gives a valuation retraction, the normalized trace.
* `pseudoCauchy_noLimit_of_coprime_degree`: Lemma 3.2, given Lemma 3.1.
* `isDependent_iff_of_coprime_degree`: Theorem A(2), given Lemma 3.1, the henselian property of `K^{1/p}` and `p ∤ [K'^{1/p} : K^{1/p}]`.

* Target: G6 (note 33, Section 3).
* Handbook: the archived Volume 10 (handbook tag archive/vol10-2026-12-07), Chapter 6 (Defect).
* Status: the abstract forms are proved. Lemma 3.1 (`NormalizedTraceValuationLe`) and the full Theorem A (`PrimeToPKeepsKind`) are stated in `Singularity.General.G6Defect.Statements` and not proved in Lean. On paper `K^{1/p}` is henselian and `[K'^{1/p} : K^{1/p}] = [K' : K]` (note 33, proof of Theorem A(2)). The axioms are `propext`, `Classical.choice` and `Quot.sound`.
* Source: note 33, Section 3; tracking issue #1237; issue #1299.
-/

universe u

namespace Singularity.General.G6Defect

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] (W : ValuationSubring Ω)

/-- **The gauge of a pseudo Cauchy sequence.** For `ρ < σ`, `v(c σ - c ρ) = v(c (ρ + 1) - c ρ)`. -/
theorem IsPseudoCauchySeq.valuation_sub_eq {c : ℕ → Ω} (hc : IsPseudoCauchySeq W c) {ρ σ : ℕ}
    (h : ρ < σ) : W.valuation (c σ - c ρ) = W.valuation (c (ρ + 1) - c ρ) := by
  rcases Nat.lt_or_ge (ρ + 1) σ with h1 | h1
  · have hlt := hc ρ (ρ + 1) σ (Nat.lt_succ_self ρ) h1
    have e : c σ - c ρ = (c σ - c (ρ + 1)) + (c (ρ + 1) - c ρ) := by ring
    rw [e, W.valuation.map_add_eq_of_lt_right hlt]
  · have hσ : σ = ρ + 1 := le_antisymm h1 h
    rw [hσ]

/-- **A criterion for a limit** (Kaplansky 1942, Lemma 1). If `v(x - c ρ) ≤ v(c (ρ + 1) - c ρ)` for each `ρ`, in multiplicative notation, then `x` is a limit of the pseudo Cauchy sequence `c`. -/
theorem isPseudoLimit_of_le {c : ℕ → Ω} (hc : IsPseudoCauchySeq W c) {x : Ω}
    (hx : ∀ ρ, W.valuation (x - c ρ) ≤ W.valuation (c (ρ + 1) - c ρ)) : IsPseudoLimit W c x := by
  intro ρ σ h
  rw [IsPseudoCauchySeq.valuation_sub_eq W hc h]
  have h2 : W.valuation (x - c (ρ + 1)) < W.valuation (c (ρ + 1) - c ρ) :=
    lt_of_le_of_lt (hx (ρ + 1)) (hc ρ (ρ + 1) (ρ + 1 + 1) (Nat.lt_succ_self ρ) (Nat.lt_succ_self _))
  have e : x - c ρ = (x - c (ρ + 1)) + (c (ρ + 1) - c ρ) := by ring
  rw [e, W.valuation.map_add_eq_of_lt_right h2]

/-- **Lemma 3.2 of note 33, abstract form.** Let `K ≤ K'` and let `τ` be a valuation retraction from `K'` to `K`. If a pseudo Cauchy sequence in `K` has no limit in `K`, then it has no limit in `K'`: for a limit `b ∈ K'`, `τ b ∈ K` is a limit. -/
theorem not_hasLimitIn_of_retraction {K K' : IntermediateField k Ω} (hKK' : K ≤ K')
    (hτ : HasValuationRetraction W K K') {c : ℕ → Ω} (hc : IsPseudoCauchyIn W K c)
    (hno : ¬ HasLimitIn W K c) : ¬ HasLimitIn W K' c := by
  rintro ⟨b, hb, hlim⟩
  obtain ⟨τ, hmap, hfix, hsub, hval⟩ := hτ
  refine hno ⟨τ b, hmap b hb, isPseudoLimit_of_le W hc.2 fun ρ => ?_⟩
  have hcρ : c ρ ∈ K := hc.1 ρ
  calc W.valuation (τ b - c ρ) = W.valuation (τ (b - c ρ)) := by
        rw [hsub b hb (c ρ) (hKK' hcρ), hfix _ hcρ]
    _ ≤ W.valuation (b - c ρ) := hval _ (sub_mem hb (hKK' hcρ))
    _ = W.valuation (c (ρ + 1) - c ρ) := hlim ρ (ρ + 1) (Nat.lt_succ_self ρ)

/-- **Theorem A(2) of note 33, abstract form.** Let `K ≤ K'`, let `K1 = K^{1/p}` and `K1' = K'^{1/p}`, and let there be valuation retractions from `K'` to `K` and from `K1'` to `K1`. Let `c` be a pseudo Cauchy sequence in `K` with no limit in `K`. Then `c` is dependent over `K'` if and only if it is dependent over `K`. -/
theorem isDependent_iff_of_retraction {K K' K1 K1' : IntermediateField k Ω} {p : ℕ}
    (hKK' : K ≤ K') (hτ : HasValuationRetraction W K K') (hK1 : ∀ x : Ω, x ∈ K1 ↔ x ^ p ∈ K)
    (hK1' : ∀ x : Ω, x ∈ K1' ↔ x ^ p ∈ K') (hτ1 : HasValuationRetraction W K1 K1')
    {c : ℕ → Ω} (hc : IsPseudoCauchyIn W K c) (hno : ¬ HasLimitIn W K c) :
    IsDependent W K' p c ↔ IsDependent W K p c := by
  constructor
  · rintro ⟨η', hη'p, -, hlim⟩
    obtain ⟨τ, hmap, hfix, hsub, hval⟩ := hτ1
    have hη'1 : η' ∈ K1' := (hK1' η').2 hη'p
    have hcK1 : ∀ ρ, c ρ ∈ K1 := fun ρ => (hK1 _).2 (pow_mem (hc.1 ρ) p)
    have hcK1' : ∀ ρ, c ρ ∈ K1' := fun ρ => (hK1' _).2 (hKK' (pow_mem (hc.1 ρ) p))
    have hηlim : IsPseudoLimit W c (τ η') := isPseudoLimit_of_le W hc.2 fun ρ => by
      calc W.valuation (τ η' - c ρ) = W.valuation (τ (η' - c ρ)) := by
            rw [hsub _ hη'1 _ (hcK1' ρ), hfix _ (hcK1 ρ)]
        _ ≤ W.valuation (η' - c ρ) := hval _ (sub_mem hη'1 (hcK1' ρ))
        _ = W.valuation (c (ρ + 1) - c ρ) := hlim ρ (ρ + 1) (Nat.lt_succ_self ρ)
    exact ⟨τ η', (hK1 _).1 (hmap _ hη'1), fun hmem => hno ⟨τ η', hmem, hηlim⟩, hηlim⟩
  · rintro ⟨η, hηp, -, hlim⟩
    exact ⟨η, hKK' hηp,
      fun hmem => not_hasLimitIn_of_retraction W hKK' hτ hc hno ⟨η, hmem, hlim⟩, hlim⟩

/-- **Lemma 3.1 of note 33 gives a valuation retraction.** Let `K ≤ K'` with the restriction of `W` to `K` a henselian local ring and `n = [K' : K]` prime to `p`. Given `NormalizedTraceValuationLe p`, the normalized trace `z ↦ n⁻¹ Tr_{K'/K}(z)` on `K'` (and `0` outside `K'`) is a valuation retraction from `K'` to `K`. It fixes `K` because `Tr(c) = n c` for `c ∈ K` and `n ≠ 0` in `Ω`. -/
theorem hasValuationRetraction_of_normalizedTrace {p : ℕ} [CharP Ω p]
    (hL : NormalizedTraceValuationLe.{u} p) {K K' : IntermediateField k Ω} (h : K ≤ K')
    (hK : HenselianLocalRing (W.comap (algebraMap K Ω))) (hn : ¬ p ∣ K.relfinrank K') :
    HasValuationRetraction W K K' := by
  classical
  have hn0 : ((K.relfinrank K' : ℕ) : Ω) ≠ 0 := fun h0 =>
    hn ((CharP.cast_eq_zero_iff Ω p _).1 h0)
  refine ⟨fun z => if hz : z ∈ K' then ((K.relfinrank K' : ℕ) : Ω)⁻¹ *
      ((Algebra.trace K (IntermediateField.extendScalars h) ⟨z, hz⟩ : K) : Ω) else 0,
    fun z hz => ?_, fun c hc => ?_, fun x hx y hy => ?_, fun z hz => ?_⟩
  · simp only [dif_pos hz]
    exact mul_mem (inv_mem (natCast_mem K _)) (SetLike.coe_mem _)
  · have hc' : c ∈ K' := h hc
    simp only [dif_pos hc']
    have e : (⟨c, hc'⟩ : IntermediateField.extendScalars h) =
        algebraMap K (IntermediateField.extendScalars h) ⟨c, hc⟩ := rfl
    rw [e, Algebra.trace_algebraMap, ← IntermediateField.relfinrank_eq_finrank_of_le h,
      nsmul_eq_mul]
    push_cast
    exact inv_mul_cancel_left₀ hn0 c
  · have hxy : x - y ∈ K' := sub_mem hx hy
    simp only [dif_pos hx, dif_pos hy, dif_pos hxy]
    have e : (⟨x - y, hxy⟩ : IntermediateField.extendScalars h) = ⟨x, hx⟩ - ⟨y, hy⟩ := rfl
    rw [e, map_sub]
    push_cast
    ring
  · simp only [dif_pos hz]
    exact hL k Ω W K K' h hK hn ⟨z, hz⟩

/-- **Lemma 3.2 of note 33, given Lemma 3.1.** Let the restriction of `W` to `K` be a henselian local ring, and let `K ≤ K'` with `[K' : K]` prime to `p`. A pseudo Cauchy sequence in `K` with no limit in `K` has no limit in `K'`. -/
theorem pseudoCauchy_noLimit_of_coprime_degree {p : ℕ} [CharP Ω p]
    (hL : NormalizedTraceValuationLe.{u} p) {K K' : IntermediateField k Ω} (h : K ≤ K')
    (hK : HenselianLocalRing (W.comap (algebraMap K Ω))) (hn : ¬ p ∣ K.relfinrank K')
    {c : ℕ → Ω} (hc : IsPseudoCauchyIn W K c) (hno : ¬ HasLimitIn W K c) :
    ¬ HasLimitIn W K' c :=
  not_hasLimitIn_of_retraction W h (hasValuationRetraction_of_normalizedTrace W hL h hK hn) hc hno

/-- **Theorem A(2) of note 33, given Lemma 3.1.** Let the restriction of `W` to `K` be a henselian local ring, let `K ≤ K'` with `[K' : K]` prime to `p`, and let `K1 = K^{1/p}` and `K1' = K'^{1/p}`. Let the restriction of `W` to `K1` be a henselian local ring and `[K1' : K1]` be prime to `p`; on paper both hold (note 33, proof of Theorem A(2)). Then a pseudo Cauchy sequence in `K` with no limit in `K` is dependent over `K'` if and only if it is dependent over `K`. -/
theorem isDependent_iff_of_coprime_degree {p : ℕ} [CharP Ω p]
    (hL : NormalizedTraceValuationLe.{u} p) {K K' K1 K1' : IntermediateField k Ω} (h : K ≤ K')
    (hK : HenselianLocalRing (W.comap (algebraMap K Ω))) (hn : ¬ p ∣ K.relfinrank K')
    (hK1 : ∀ x : Ω, x ∈ K1 ↔ x ^ p ∈ K) (hK1' : ∀ x : Ω, x ∈ K1' ↔ x ^ p ∈ K')
    (hK1h : HenselianLocalRing (W.comap (algebraMap K1 Ω))) (hn1 : ¬ p ∣ K1.relfinrank K1')
    {c : ℕ → Ω} (hc : IsPseudoCauchyIn W K c) (hno : ¬ HasLimitIn W K c) :
    IsDependent W K' p c ↔ IsDependent W K p c := by
  have h1 : K1 ≤ K1' := fun x hx => (hK1' x).2 (h ((hK1 x).1 hx))
  exact isDependent_iff_of_retraction W h (hasValuationRetraction_of_normalizedTrace W hL h hK hn)
    hK1 hK1' (hasValuationRetraction_of_normalizedTrace W hL h1 hK1h hn1) hc hno

end Singularity.General.G6Defect
