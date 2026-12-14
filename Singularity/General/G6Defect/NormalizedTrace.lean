/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.General.G6Defect.PrimeToP
import Singularity.Valuation.T1HenselExtension
import Singularity.Monomialization.Valuation.KaplanskyDominant
import Mathlib.RingTheory.Trace.Basic

/-!
# The normalized trace over a henselian field

This file proves Lemma 3.1 of note 33 for a prime `p`, over an algebraically closed field `Ω`, and the parts of Theorem A of note 33 that follow from it.

* `valuation_trace_le`: over a henselian field `K`, the trace of a finite extension `K'/K` does not lower values: `v(Tr z) ≤ v(z)` in multiplicative notation.
* `valuation_normalizedTrace_le`: Lemma 3.1 of note 33 for a prime `p`. If `n = [K' : K]` is prime to `p`, then `v(n⁻¹ Tr z) ≤ v(z)`.
* `hasValuationRetraction_of_prime`: the normalized trace is a valuation retraction from `K'` to `K`.
* `not_hasLimitIn_of_prime`: Lemma 3.2 of note 33. A pseudo Cauchy sequence in `K` with no limit in `K` has no limit in `K'`.
* `isWitness_map`: a witness over `K` is a witness over `K'` of the same degree.
* `isDependent_iff_of_prime`: Theorem A(2) of note 33. The sequence is dependent over `K'` if and only if it is dependent over `K`.
* `exists_lt_of_not_hasLimitIn`: Theorem A(3) of note 33. The values `v(t - c n)` at a limit `t` are cofinal in `v(t - K')`.
* `primeToPKeepsKind_of_degree_le`: Theorem A of note 33, given the part of A(1) that each witness over `K'` has degree at least `p`.

* Target: G6 (note 33, Section 3).
* Handbook: the archived Volume 10 (handbook tag archive/vol10-2026-12-07), Chapter 6 (Defect).
* Status: Lemma 3.1 is proved for a prime `p` and an algebraically closed `Ω`. Theorem A is proved except one part of A(1): each witness over `K'` has degree at least `p`. That part is a hypothesis of `primeToPKeepsKind_of_degree_le`. The axioms are `propext`, `Classical.choice` and `Quot.sound`.
* Source: note 33, Section 3; tracking issue #1237; issue #1299.

## The proof

Lemma 3.1. The trace of `z` is `m` times the sum of the roots of the minimal polynomial of `z` over `K`, for a natural number `m`. These roots are conjugates of `z` over `K`, so they have the value of `z`, because `K` is henselian (`Singularity.valuation_eq_of_isConjRoot_of_henselian`). A natural number has value at most `1`. So `v(Tr z) ≤ v(z)`. In characteristic `p`, a natural number `n` prime to `p` is a nonzero element of the prime field, so it has value `1` (`Singularity.Monomialization.valuation_natCast_eq_one_of_ne_zero`).

Theorem A(2). The book uses a retraction from `K'^{1/p}` to `K^{1/p}`, which asks that `K^{1/p}` is henselian and that `p` does not divide `[K'^{1/p} : K^{1/p}]`. Here the retraction `τ` from `K'` to `K` is enough. For a limit `η'` of `c` with `η' ^ p ∈ K'`, let `η` be a `p`-th root of `τ(η' ^ p)` in `Ω`. Then `(η - c ρ) ^ p = τ((η' - c ρ) ^ p)`, so `v(η - c ρ) ≤ v(η' - c ρ)`, and `η` is a limit of `c` with `η ^ p ∈ K`.

Theorem A(3). If `v(t - e) ≤ v(t - c n)` for each `n`, then `v(e - c n) ≤ v(t - c n)` for each `n`, so `e` is a limit of `c` (`isPseudoLimit_of_le`). So A(3) follows from Lemma 3.2 over `K'`, without the hypothesis that the values are cofinal in `v(t - K)`.

## Lemma 3.1 at `p = 0`

`NormalizedTraceValuationLe 0` is false as stated: `CharP Ω 0` allows mixed characteristic, and then `n` need not be a unit of the valuation ring. Lemma 3.1 holds when `n` has value `1`, which in characteristic `p` prime is the hypothesis that `p` does not divide `n`.
-/

universe u

namespace Singularity.General.G6Defect

open Polynomial

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] (W : ValuationSubring Ω)

/-- **The trace does not lower values.** Let `Ω` be algebraically closed, let the restriction of `W` to `K` be a henselian local ring, and let `K'/K` be finite. Then `v(Tr_{K'/K} z) ≤ v(z)` in multiplicative notation, for each `z ∈ K'`. -/
theorem valuation_trace_le [IsAlgClosed Ω] {K K' : IntermediateField k Ω} (h : K ≤ K')
    (hK : HenselianLocalRing (W.comap (algebraMap K Ω)))
    [FiniteDimensional K (IntermediateField.extendScalars h)]
    (z : IntermediateField.extendScalars h) :
    W.valuation ((Algebra.trace K (IntermediateField.extendScalars h) z : K) : Ω) ≤
      W.valuation (z : Ω) := by
  classical
  have := hK
  have hzi : IsIntegral K (z : Ω) :=
    (Algebra.IsIntegral.isIntegral z).algebraMap
  have hroot : ∀ r ∈ (minpoly K z).aroots Ω, W.valuation r ≤ W.valuation (z : Ω) := by
    intro r hr
    have hr0 : aeval r (minpoly K (z : Ω)) = 0 := by
      rw [show (z : Ω) = algebraMap (IntermediateField.extendScalars h) Ω z from rfl,
        minpoly.algebraMap_eq (algebraMap (IntermediateField.extendScalars h) Ω).injective]
      exact (mem_aroots'.1 hr).2
    exact (valuation_eq_of_isConjRoot_of_henselian W hzi
      (isConjRoot_of_aeval_eq_zero hzi hr0)).le
  have hsum : ∀ s : Multiset Ω, (∀ r ∈ s, W.valuation r ≤ W.valuation (z : Ω)) →
      W.valuation s.sum ≤ W.valuation (z : Ω) := by
    intro s
    induction s using Multiset.induction_on with
    | empty =>
      intro _
      rw [Multiset.sum_zero, map_zero]
      exact zero_le
    | cons a s ih =>
      intro hs
      rw [Multiset.sum_cons]
      exact (W.valuation.map_add _ _).trans (max_le (hs a (Multiset.mem_cons_self a s))
        (ih fun r hr => hs r (Multiset.mem_cons_of_mem hr)))
  have e : ((Algebra.trace K (IntermediateField.extendScalars h) z : K) : Ω) =
      algebraMap K Ω (Algebra.trace K (IntermediateField.extendScalars h) z) := rfl
  rw [e, trace_eq_sum_roots (x := z) (IsAlgClosed.splits _), nsmul_eq_mul, map_mul]
  exact mul_le_of_le_one_of_le (W.valuation_le_one ⟨_, natCast_mem W _⟩) (hsum _ hroot)

/-- **Lemma 3.1 of note 33 for a prime `p`.** Let `Ω` be algebraically closed of characteristic `p` prime, let the restriction of `W` to `K` be a henselian local ring, and let `K ≤ K'` with `n = [K' : K]` prime to `p`. Then the normalized trace `τ = n⁻¹ Tr_{K'/K}` does not lower values: `v(τ z) ≤ v(z)` in multiplicative notation, for each `z ∈ K'`. This is `NormalizedTraceValuationLe p` for `p` prime and `Ω` algebraically closed. -/
theorem valuation_normalizedTrace_le {p : ℕ} (hp : p.Prime) [CharP Ω p] [IsAlgClosed Ω]
    {K K' : IntermediateField k Ω} (h : K ≤ K')
    (hK : HenselianLocalRing (W.comap (algebraMap K Ω))) (hn : ¬ p ∣ K.relfinrank K')
    (z : IntermediateField.extendScalars h) :
    W.valuation (((K.relfinrank K' : ℕ) : Ω)⁻¹ *
      ((Algebra.trace K (IntermediateField.extendScalars h) z : K) : Ω)) ≤
        W.valuation (z : Ω) := by
  have := Fact.mk hp
  have : FiniteDimensional K (IntermediateField.extendScalars h) := by
    apply Module.finite_of_finrank_pos
    rw [← IntermediateField.relfinrank_eq_finrank_of_le h]
    exact Nat.pos_of_ne_zero fun h0 => hn (h0 ▸ dvd_zero p)
  have hn0 : ((K.relfinrank K' : ℕ) : Ω) ≠ 0 := fun h0 =>
    hn ((CharP.cast_eq_zero_iff Ω p _).1 h0)
  rw [map_mul, map_inv₀, Monomialization.valuation_natCast_eq_one_of_ne_zero W.valuation p hn0,
    inv_one, one_mul]
  exact valuation_trace_le W h hK z

/-- **The normalized trace is a valuation retraction**, for a prime `p`. Let `Ω` be algebraically closed of characteristic `p`, let the restriction of `W` to `K` be a henselian local ring, and let `K ≤ K'` with `[K' : K]` prime to `p`. Then the normalized trace `z ↦ n⁻¹ Tr_{K'/K}(z)` on `K'` (and `0` outside `K'`) is a valuation retraction from `K'` to `K`. -/
theorem hasValuationRetraction_of_prime {p : ℕ} (hp : p.Prime) [CharP Ω p] [IsAlgClosed Ω]
    {K K' : IntermediateField k Ω} (h : K ≤ K')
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
    exact valuation_normalizedTrace_le W hp h hK hn ⟨z, hz⟩

/-- **Lemma 3.2 of note 33 for a prime `p`.** Let `Ω` be algebraically closed of characteristic `p`, let the restriction of `W` to `K` be a henselian local ring, and let `K ≤ K'` with `[K' : K]` prime to `p`. A pseudo Cauchy sequence in `K` with no limit in `K` has no limit in `K'`. -/
theorem not_hasLimitIn_of_prime {p : ℕ} (hp : p.Prime) [CharP Ω p] [IsAlgClosed Ω]
    {K K' : IntermediateField k Ω} (h : K ≤ K')
    (hK : HenselianLocalRing (W.comap (algebraMap K Ω))) (hn : ¬ p ∣ K.relfinrank K')
    {c : ℕ → Ω} (hc : IsPseudoCauchyIn W K c) (hno : ¬ HasLimitIn W K c) :
    ¬ HasLimitIn W K' c :=
  not_hasLimitIn_of_retraction W h (hasValuationRetraction_of_prime W hp h hK hn) hc hno

/-- **A witness over `K` is a witness over `K'`.** For `K ≤ K'`, the image of a witness `P` over `K` in `K'[X]` is a witness, and it has the degree of `P`. -/
theorem isWitness_map {K K' : IntermediateField k Ω} (h : K ≤ K') {c : ℕ → Ω} {P : K[X]}
    (hP : IsWitness W c P) :
    IsWitness W c (P.map (IntermediateField.inclusion h).toRingHom) ∧
      (P.map (IntermediateField.inclusion h).toRingHom).natDegree = P.natDegree := by
  have e : ∀ x : Ω, aeval x (P.map (IntermediateField.inclusion h).toRingHom) = aeval x P :=
    fun x => by
      rw [aeval_def, aeval_def, eval₂_map]
      rfl
  refine ⟨?_, natDegree_map_eq_of_injective (IntermediateField.inclusion h).toRingHom.injective _⟩
  unfold IsWitness at hP ⊢
  simpa only [e] using hP

/-- **Theorem A(2) of note 33 for a prime `p`.** Let `Ω` be algebraically closed of characteristic `p`, let the restriction of `W` to `K` be a henselian local ring, and let `K ≤ K'` with `[K' : K]` prime to `p`. Then a pseudo Cauchy sequence in `K` with no limit in `K` is dependent over `K'` if and only if it is dependent over `K`. Unlike `isDependent_iff_of_coprime_degree`, this asks nothing of `K^{1/p}`: the `p`-th root of the retraction from `K'` to `K` is a retraction from `K'^{1/p}` to `K^{1/p}`. -/
theorem isDependent_iff_of_prime {p : ℕ} (hp : p.Prime) [CharP Ω p] [IsAlgClosed Ω]
    {K K' : IntermediateField k Ω} (h : K ≤ K')
    (hK : HenselianLocalRing (W.comap (algebraMap K Ω))) (hn : ¬ p ∣ K.relfinrank K')
    {c : ℕ → Ω} (hc : IsPseudoCauchyIn W K c) (hno : ¬ HasLimitIn W K c) :
    IsDependent W K' p c ↔ IsDependent W K p c := by
  have := Fact.mk hp
  have hno' := not_hasLimitIn_of_prime W hp h hK hn hc hno
  obtain ⟨τ, hmap, hfix, hsub, hval⟩ := hasValuationRetraction_of_prime W hp h hK hn
  constructor
  · rintro ⟨η', hη'p, -, hlim⟩
    obtain ⟨η, hη⟩ := IsAlgClosed.exists_pow_nat_eq (τ (η' ^ p)) hp.pos
    have hηlim : IsPseudoLimit W c η := isPseudoLimit_of_le W hc.2 fun ρ => by
      have hcρ : c ρ ^ p ∈ K := pow_mem (hc.1 ρ) p
      have e1 : (η - c ρ) ^ p = τ ((η' - c ρ) ^ p) := by
        rw [sub_pow_char, sub_pow_char, hη, hsub _ hη'p _ (h hcρ), hfix _ hcρ]
      have e2 : W.valuation (η - c ρ) ^ p ≤ W.valuation (η' - c ρ) ^ p := by
        rw [← map_pow, ← map_pow, e1]
        refine hval _ ?_
        rw [sub_pow_char]
        exact sub_mem hη'p (h hcρ)
      rw [← hlim ρ (ρ + 1) (Nat.lt_succ_self ρ)]
      exact (pow_le_pow_iff_left₀ zero_le zero_le hp.ne_zero).1 e2
    refine ⟨η, ?_, fun hmem => hno ⟨η, hmem, hηlim⟩, hηlim⟩
    rw [hη]
    exact hmap _ hη'p
  · rintro ⟨η, hηp, -, hlim⟩
    exact ⟨η, h hηp, fun hmem => hno' ⟨η, hmem, hlim⟩, hlim⟩

/-- **Theorem A(3) of note 33.** Let `c` be a pseudo Cauchy sequence with no limit in `K'`, and let `t` be a limit of `c`. Then the values `v(t - c n)` are cofinal in `v(t - K')`: for each `e ∈ K'` some `n` has `v(t - c n) < v(t - e)`, in multiplicative notation. -/
theorem exists_lt_of_not_hasLimitIn {K' : IntermediateField k Ω} {c : ℕ → Ω}
    (hc : IsPseudoCauchySeq W c) (hno : ¬ HasLimitIn W K' c) {t : Ω} (ht : IsPseudoLimit W c t) :
    ∀ e ∈ K', ∃ n, W.valuation (t - c n) < W.valuation (t - e) := by
  intro e he
  by_contra hcon
  push Not at hcon
  refine hno ⟨e, he, isPseudoLimit_of_le W hc fun ρ => ?_⟩
  calc W.valuation (e - c ρ) = W.valuation ((t - c ρ) - (t - e)) := by congr 1; ring
    _ ≤ max (W.valuation (t - c ρ)) (W.valuation (t - e)) := W.valuation.map_sub _ _
    _ ≤ W.valuation (t - c ρ) := max_le le_rfl (hcon ρ)
    _ = W.valuation (c (ρ + 1) - c ρ) := ht ρ (ρ + 1) (Nat.lt_succ_self ρ)

/-- **Theorem A of note 33, given the degree bound over `K'`.** Let `Ω` be algebraically closed of characteristic `p` prime, let the restriction of `W` to `K` be a henselian local ring, let `c` be a pseudo Cauchy sequence in `K` of degree `p` over `K`, and let `K ≤ K'` with `[K' : K]` prime to `p`. If each witness of `c` over `K'` has degree at least `p`, then the conclusion of `PrimeToPKeepsKind p` holds: `c` is of degree `p` over `K'`, it is dependent over `K'` if and only if it is dependent over `K`, and the values `v(t - c n)` at a limit `t` are cofinal in `v(t - K')`. The rest of A(1), no limit in `K'` and a witness of degree `p` over `K'`, is proved here. -/
theorem primeToPKeepsKind_of_degree_le {p : ℕ} (hp : p.Prime) [CharP Ω p] [IsAlgClosed Ω]
    {K K' : IntermediateField k Ω} {c : ℕ → Ω}
    (hK : HenselianLocalRing (W.comap (algebraMap K Ω))) (h : K ≤ K')
    (hn : ¬ p ∣ K.relfinrank K') (hc : IsPseudoCauchyIn W K c) (hdeg : IsOfDegree W K c p)
    (hdeg' : ∀ Q : K'[X], IsWitness W c Q → p ≤ Q.natDegree) :
    IsOfDegree W K' c p ∧ (IsDependent W K' p c ↔ IsDependent W K p c) ∧
      ∀ t : Ω, IsPseudoLimit W c t → (∀ e ∈ K, ∃ n, W.valuation (t - c n) < W.valuation (t - e)) →
        ∀ e ∈ K', ∃ n, W.valuation (t - c n) < W.valuation (t - e) := by
  obtain ⟨hno, ⟨P, hPdeg, hP⟩, -⟩ := hdeg
  have hno' := not_hasLimitIn_of_prime W hp h hK hn hc hno
  obtain ⟨hP', hdeg''⟩ := isWitness_map W h hP
  exact ⟨⟨hno', ⟨_, hdeg''.trans hPdeg, hP'⟩, hdeg'⟩, isDependent_iff_of_prime W hp h hK hn hc hno,
    fun t ht _ => exists_lt_of_not_hasLimitIn W hc.2 hno' ht⟩

end Singularity.General.G6Defect
