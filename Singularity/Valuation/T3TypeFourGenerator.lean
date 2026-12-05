/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3CosetNormalForm
import Singularity.Valuation.T3OrthogonalPerturb
import Singularity.Valuation.T3TypeFourTower

/-!
# A generator of a step of degree `p`

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box K3 of the proof tree, chain A, sixth module. It proves the claim (*) of the proof of Theorem 7.13.29 of Volume 9 of the handbook, that is Steps 2 to 6 of that proof. With Steps 0 and 1 in `T3TypeFourTower`, this proves Theorem 7.13.29 with no named hypothesis. Theorem 7.13.29 is Theorem A of the route C report and the type 4 case of [Tem3, Theorem 6.3.1(i)].

The fields are subfields of one complete algebraically closed valued field `Ω` of characteristic `p` with values in `ℝ≥0`. Small values mean near elements. The base `k` is perfect and tame-closed. The field `E ⊇ k` is closed, it is approximated by the algebraic closure of `k`, and it is split over `k`. The element `t ∈ E` is a split coordinate over `k` (`T3SplitCoordinate.IsSplitAt k t D`), and `K` is the closure of `k(t)`, that is `adjoinClosure k t`.

## Main results

* `Singularity.T3TypeFourGenerator.le_of_relfinrank_eq_prime`: if `[E : K] = p` and `β ∈ E` is not in `K`, then each field `N` that contains `K` and `β` contains `E`.
* `Singularity.T3TypeFourGenerator.exists_generator_step`: the claim (*) of the proof of Theorem 7.13.29. If `[E : K] = p`, then `E` is the closure of `k(T)` for some `T ∈ E`.
* `Singularity.T3TypeFourGenerator.generatorStepStatement_holds`: the named statement `T3TypeFourTower.GeneratorStepStatement p Ω` holds.
* `Singularity.T3TypeFourGenerator.exists_generator_of_isSplitOver`: Theorem 7.13.29. It has the shape of the hypothesis `hA` of `T3TameClosureDescent.exists_kummer_generator`.
* `Singularity.T3TypeFourGenerator.typeFourGeneratorStatement_holds`: the named statement `T3TypeFourSplit.TypeFourGeneratorStatement p` holds for each `p`.

## The proof

The valuation is not trivial on `k`, because `k` has the split coordinate `t` (`T3TypeFourTower.exists_valuation_ne_of_isSplitAt`). By (R2) of the handbook, `K` is tame-closed (`T3TameClosedField.isTameClosed_of_isAlgApprox`). Proposition 7.13.21 (`T3CriticalCoset.exists_isCriticalCoset`) gives `g (T) = T ^ p - a T + b` with (C1) over `K` and `α ∈ E` with (C2). Proposition 7.13.25 (`T3CosetNormalForm.exists_normalForm`) moves `b` to `b₀ + b₁ t` with `b₀, b₁ ∈ k`, and `α` to `α - c`. Step 4 shows `b₁ ≠ 0`. If `a = 1`, a root `β ∉ K` of the Artin-Schreier equation (Lemma 7.13.22) generates `E` (Step 5). If `a = 0`, then `b' = -α ^ p` is near `b₀ + b₁ t`, so the closure `K'` of `k(b')` has the degree `p` under `E` (Lemmas 7.13.27 and 7.13.28, `T3OrthogonalPerturb.finrank_adjoinClosure_eq_of_lt_dist`). Lemma 7.13.20 (`T3GaussPoint.pow_ne_of_isLimit`) shows `α ∉ K'`, so `α` generates `E` (Step 6).

## The scope

* Step 0 and Step 1 of the proof of Theorem 7.13.29, the tower of steps of degree `p` and the passage to the closure, are in `T3TypeFourTower`. That module takes the claim (*) as the named statement `GeneratorStepStatement`, and this file proves it.
* The hypothesis `hA` does not say that `L` is closed. `T3TypeFourTower.exists_generator_of_step` works with the closure of `L`. The hypothesis `hA` does not say that the valuation is not trivial on `k`. The claim (*) gets this from the split coordinate `t`.
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it, and it does not prove a part of a proof of it.

## References

* The handbook, Volume 9, Section 7.13: Lemma 7.13.20, Proposition 7.13.21, Lemma 7.13.22, Proposition 7.13.25, Lemmas 7.13.27 and 7.13.28, and Theorem 7.13.29.
* The route C report, Part 1: Theorem A.
* [Tem3] M. Temkin, Tame distillation and desingularization by p-alterations, Ann. of Math. 186 (2017), arXiv:1508.06255, Theorem 6.3.1.
-/

open scoped NNReal Polynomial

open Polynomial

namespace Singularity

namespace T3TypeFourGenerator

open T3QuotedInputs T3SplitCoordinate T3PDegreeAtMostM T3CriticalCoset

/-! ### An auxiliary fact -/

section Aux

variable {Ω : Type*} [Field Ω]

variable (p : ℕ) [hp : Fact p.Prime]

/-- **A step of prime degree is simple** (Volume 9, the end of Steps 5 and 6 of the proof of Theorem 7.13.29 of the handbook). Let `K ≤ E` with `[E : K] = p`, and let `β ∈ E` with `β ∉ K`. Then each field `N` that contains `K` and `β` contains `E`. Indeed `K(β)` has a degree over `K` that divides `p` and is not `1`, so `E = K(β)`. -/
theorem le_of_relfinrank_eq_prime {K E N : Subfield Ω} (hKE : K ≤ E)
    (hdeg : Subfield.relfinrank K E = p) {β : Ω} (hβE : β ∈ E) (hβK : β ∉ K) (hKN : K ≤ N)
    (hβN : β ∈ N) : E ≤ N := by
  set E' := (IntermediateField.adjoin K {β}).toSubfield with hE'
  have hKE' : K ≤ E' := fun x hx => (IntermediateField.adjoin K {β}).algebraMap_mem ⟨x, hx⟩
  have hE'E : E' ≤ E := fun x hx =>
    (IntermediateField.adjoin_simple_le_iff.2 (show β ∈ Subfield.extendScalars hKE from hβE)) hx
  have hE'N : E' ≤ N := fun x hx =>
    (IntermediateField.adjoin_simple_le_iff.2 (show β ∈ Subfield.extendScalars hKN from hβN)) hx
  have hmul := Subfield.relfinrank_mul_relfinrank hKE' hE'E
  rw [hdeg] at hmul
  have h1 : Subfield.relfinrank K E' ≠ 1 := fun h =>
    hβK (Subfield.relfinrank_eq_one_iff.1 h (IntermediateField.mem_adjoin_simple_self K β))
  have h2 : Subfield.relfinrank E' E = 1 := by
    rcases (Nat.dvd_prime hp.out).1 (Dvd.intro _ hmul) with h | h
    · exact absurd h h1
    · rw [h] at hmul
      exact Nat.eq_of_mul_eq_mul_left hp.out.pos (hmul.trans (mul_one p).symm)
  exact (Subfield.relfinrank_eq_one_iff.1 h2).trans hE'N

end Aux

/-! ### The claim (*) of the proof of Theorem 7.13.29 -/

section Step

variable {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0] [IsAlgClosed Ω]
  [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial] [CompleteSpace Ω] (p : ℕ) [hp : Fact p.Prime]
  [CharP Ω p]

/-- **A generator of a step of degree `p`** (Volume 9, the claim (*) and Steps 2 to 6 of the proof of Theorem 7.13.29 of the handbook, Theorem A of the route C report, and [Tem3, Theorem 6.3.1(i)] in the type 4 case). Let `k` be perfect and tame-closed. Let `E ⊇ k` be closed, approximated by the algebraic closure of `k`, and split over `k`. Let `t ∈ E` be a split coordinate over `k`, and let `K ≤ E` be the closure of `k(t)` with `[E : K] = p`. Then `E` lies in the closure of `k(T)` for some `T ∈ E`. -/
theorem exists_generator_step {k E : Subfield Ω} {t : Ω} {D : ℝ≥0}
    (hkp : ∀ a ∈ k, ∃ b ∈ k, b ^ p = a)
    (hkt : IsTameClosed (Valued.v : Valuation Ω ℝ≥0).valuationSubring k)
    (hEc : IsClosed (E : Set Ω)) (hkE : k ≤ E)
    (happrox : IsAlgApprox (Valued.v : Valuation Ω ℝ≥0).valuationSubring k E)
    (hs : IsSplitOver (Valued.v : Valuation Ω ℝ≥0).valuationSubring k E)
    (ht : IsSplitAt k t D) (htE : adjoinClosure k t ≤ E)
    (hdeg : Subfield.relfinrank (adjoinClosure k t) E = p) :
    ∃ T ∈ E, E ≤ adjoinClosure k T := by
  have he := Valuation.isEquiv_valuation_valuationSubring (Valued.v : Valuation Ω ℝ≥0)
  set K := adjoinClosure k t with hKdef
  obtain ⟨x₀, hx₀k, hx₀⟩ := T3TypeFourTower.exists_valuation_ne_of_isSplitAt ht
  have hkK : k ≤ K := le_adjoinClosure k t
  have hKc : IsClosed (K : Set Ω) := isClosed_adjoinClosure k t
  have hHK : T3AxSenTate.IsHenselianIn K :=
    T3ClosurePDegree.isHenselianIn_of_isClosed hKc ⟨x₀, hkK hx₀k, hx₀⟩
  have hHE : T3AxSenTate.IsHenselianIn E :=
    T3ClosurePDegree.isHenselianIn_of_isClosed hEc ⟨x₀, hkE hx₀k, hx₀⟩
  have hKt : IsTameClosed (Valued.v : Valuation Ω ℝ≥0).valuationSubring K :=
    T3TameClosedField.isTameClosed_of_isAlgApprox hkt hkK
      (T3TameClosedField.isAlgApprox_of_le happrox htE) hHK
  have hKcf : IsClosedField (Valued.v : Valuation Ω ℝ≥0).valuationSubring K :=
    T3BaseChangeHR.isClosedField_iff.2 hKc
  -- Step 2: the equation.
  obtain ⟨a, ha, b, hb, s, hs0, has, hcos, α, hαE, hα⟩ :=
    exists_isCriticalCoset hKt hKcf hHK htE hdeg
  -- Step 3: the normal form.
  obtain ⟨c, hc, d, hd, b₀, hb₀, b₁, hb₁, heq⟩ :=
    T3CosetNormalForm.exists_normalForm p ht hkp ha hs0 has hb hcos
  have hcos' := T3CosetNormalForm.isCriticalCoset_move p hcos hc hd
  rw [heq] at hcos'
  obtain ⟨α', hα'⟩ : ∃ α' : Ω, α' = α - c := ⟨_, rfl⟩
  have hα'E : α' ∈ E := hα' ▸ sub_mem hαE (htE hc)
  have hg : Valued.v (α' ^ p - a * α' + (b₀ + b₁ * t)) < s := by
    rw [← heq, T3CosetNormalForm.pow_sub_mul_add_move p, hα', sub_add_cancel]
    exact Valuation.map_add_lt _ hα hd
  -- Step 4: `b₁ ≠ 0`.
  have hb₁0 : b₁ ≠ 0 := by
    rintro rfl
    rw [zero_mul, add_zero] at hcos' hg
    rcases ha with rfl | rfl
    · obtain ⟨e, hek, hep⟩ := hkp (-b₀) (neg_mem hb₀)
      have h := hcos'.1 e (hkK hek)
      rw [hep, zero_mul, sub_zero, neg_add_cancel, map_zero] at h
      exact absurd h (not_lt.2 zero_le)
    · obtain rfl := has rfl
      rw [one_mul] at hg
      obtain ⟨β, hβE, hβ0, hαβ⟩ := exists_artinSchreier_root hHE (hkE hb₀) hα'E hg
      have hβalg : IsAlgebraic k β := by
        refine ⟨X ^ p - (X - C (⟨b₀, hb₀⟩ : k)), ((monic_X_pow p).sub_of_left ?_).ne_zero, ?_⟩
        · rw [degree_X_pow, degree_X_sub_C]
          exact_mod_cast hp.out.one_lt
        · rw [map_sub, map_sub, aeval_X_pow, aeval_X, aeval_C]
          change β ^ p - (β - b₀) = 0
          linear_combination hβ0
      obtain ⟨e, hek, hev⟩ := hs α' hα'E β hβalg 1 (he.lt_iff_lt.1 (by rwa [map_one]))
      have hev' : Valued.v (e - α') < 1 := by
        rw [Valuation.map_sub_swap, ← map_one (Valued.v : Valuation Ω ℝ≥0)]
        exact he.lt_iff_lt.2 hev
      have h := hcos'.1 e (hkK hek)
      have hid : e ^ p - 1 * e + b₀ = (α' ^ p - α' + b₀) + ((e - α') ^ p - 1 * (e - α')) := by
        rw [sub_pow_char]
        ring
      rw [hid] at h
      exact absurd h (not_lt.2 (Valuation.map_add_lt _ hg
        (T3CosetNormalForm.valuation_pow_sub_mul_lt p (Or.inr rfl) hev'.le hev')).le)
  -- The closure of `k(b₀ + b₁ t)` contains `K`.
  have hb'K : b₀ + b₁ * t ∈ K := add_mem (hkK hb₀) (mul_mem (hkK hb₁) (mem_adjoinClosure k t))
  have hKle : ∀ N : Subfield Ω, k ≤ N → IsClosed (N : Set Ω) → b₀ + b₁ * t ∈ N → K ≤ N :=
    fun N hkN hN hbN => by
      refine adjoinClosure_le hkN ?_ hN
      have htt : t = (b₀ + b₁ * t - b₀) / b₁ := by
        rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hb₁0]
      rw [htt]
      exact div_mem (sub_mem hbN (hkN hb₀)) (hkN hb₁)
  rcases ha with rfl | rfl
  · -- Step 6: the case `a = 0`.
    set b' := b₀ + b₁ * t with hb'
    have hsplit : IsSplitAt k b' (Valued.v b₁ * D) := by
      have h := ht.mul_add hb₁ hb₁0 hb₀
      rw [add_comm] at h
      exact h
    have hsD : s ≤ Valued.v b₁ * D := by
      refine le_of_not_gt fun hlt => ?_
      obtain ⟨c', hc'k, hc'⟩ := hsplit.near s hlt
      obtain ⟨e, hek, hep⟩ := hkp (-c') (neg_mem hc'k)
      have h := hcos'.1 e (hkK hek)
      rw [hep, zero_mul, sub_zero, neg_add_eq_sub] at h
      exact lt_asymm h hc'
    have hb''E : -α' ^ p ∈ E := neg_mem (pow_mem hα'E p)
    have hzz : Valued.v (-α' ^ p - b') < Valued.v b₁ * D := by
      have h : -α' ^ p - b' = -(α' ^ p - 0 * α' + b') := by ring
      rw [h, Valuation.map_neg]
      exact hg.trans_le hsD
    have hb'E : adjoinClosure k b' ≤ E := adjoinClosure_le hkE (htE hb'K) hEc
    have hKeq : adjoinClosure k b' = K :=
      le_antisymm (adjoinClosure_le hkK hb'K hKc)
        (hKle _ (le_adjoinClosure k b') (isClosed_adjoinClosure k b') (mem_adjoinClosure k b'))
    have hdeg' : Subfield.relfinrank (adjoinClosure k b') E = p := by
      rw [hKeq]
      exact hdeg
    have : FiniteDimensional (adjoinClosure k b') (Subfield.extendScalars hb'E) := by
      have h := hdeg'
      rw [Subfield.relfinrank_eq_finrank_of_le hb'E] at h
      exact Module.finite_of_finrank_pos (by rw [h]; exact hp.out.pos)
    have hb''L : adjoinClosure k (-α' ^ p) ≤ E := adjoinClosure_le hkE hb''E hEc
    obtain ⟨-, hfr⟩ := T3OrthogonalPerturb.finrank_adjoinClosure_eq_of_lt_dist ⟨x₀, hx₀k, hx₀⟩
      hsplit.pos (fun γ hγ => (hsplit.far γ hγ).le) hzz hb'E hb''L
    have hdeg'' : Subfield.relfinrank (adjoinClosure k (-α' ^ p)) E = p := by
      rw [Subfield.relfinrank_eq_finrank_of_le hb''L, hfr,
        ← Subfield.relfinrank_eq_finrank_of_le hb'E, hdeg']
    have hneg : (-α') ^ p = -α' ^ p := by
      simpa [frobenius_def] using map_neg (frobenius Ω p) α'
    have hα'K : α' ∉ adjoinClosure k (-α' ^ p) := fun hmem => by
      have hlim : IsLimit (Valued.v : Valuation Ω ℝ≥0).valuationSubring
          (Subfield.closure (insert (-α' ^ p) (k : Set Ω))) (-α') :=
        T3BaseChangeHR.isLimit_iff_mem_closure.2 (neg_mem hmem)
      refine T3GaussPoint.pow_ne_of_isLimit p hsplit.pos (fun γ hγ => ?_) hlim hneg
      rw [T3SplitCoordinate.valuation_sub_eq_of_lt (hzz.trans (hsplit.far γ hγ))]
      exact (hsplit.far γ hγ).le
    refine ⟨α', hα'E, le_of_relfinrank_eq_prime p hb''L hdeg'' hα'E hα'K
      (adjoinClosure_le (le_adjoinClosure k α')
        (neg_mem (pow_mem (mem_adjoinClosure k α') p)) (isClosed_adjoinClosure k α'))
      (mem_adjoinClosure k α')⟩
  · -- Step 5: the case `a = 1`.
    obtain rfl := has rfl
    obtain ⟨β, hβE, hβK, hβ0, -⟩ :=
      exists_artinSchreier_root_not_mem htE hHE hb'K hcos' hα'E hg
    refine ⟨β, hβE, le_of_relfinrank_eq_prime p htE hdeg hβE hβK
      (hKle _ (le_adjoinClosure k β) (isClosed_adjoinClosure k β) ?_) (mem_adjoinClosure k β)⟩
    have hb : b₀ + b₁ * t = β - β ^ p := by linear_combination hβ0
    rw [hb]
    exact sub_mem (mem_adjoinClosure k β) (pow_mem (mem_adjoinClosure k β) p)

/-- **The claim (*) holds** (Volume 9, Steps 2 to 6 of the proof of Theorem 7.13.29 of the handbook). The named statement `T3TypeFourTower.GeneratorStepStatement p Ω` holds. -/
theorem generatorStepStatement_holds : T3TypeFourTower.GeneratorStepStatement p Ω :=
  fun _ _ _ _ hkp hkt hEc hkE happrox hs ht htE hdeg =>
    exists_generator_step p hkp hkt hEc hkE happrox hs ht htE hdeg

/-- **Theorem A** (Volume 9, Theorem 7.13.29 of the handbook, Theorem A of the route C report, and [Tem3, Theorem 6.3.1(i)] in the type 4 case). Let `k'` be closed, perfect and tame-closed. Let `L` be one-dimensional of type 4 over `k'` and split over `k'`. Then some `t ∈ L` makes each element of `L` a limit of the field `k'(t)`. The statement has the shape of the hypothesis `hA` of `T3TameClosureDescent.exists_kummer_generator`. -/
theorem exists_generator_of_isSplitOver (k' L : Subfield Ω)
    (hkc : IsClosedField (Valued.v : Valuation Ω ℝ≥0).valuationSubring k')
    (hkp : ∀ a ∈ k', ∃ b ∈ k', b ^ p = a)
    (hkt : IsTameClosed (Valued.v : Valuation Ω ℝ≥0).valuationSubring k')
    (hT : IsOneDimTypeFour (Valued.v : Valuation Ω ℝ≥0).valuationSubring k' L)
    (hs : IsSplitOver (Valued.v : Valuation Ω ℝ≥0).valuationSubring k' L) :
    ∃ t ∈ L, ∀ y ∈ L, IsLimit (Valued.v : Valuation Ω ℝ≥0).valuationSubring
      (Subfield.closure (insert t (k' : Set Ω))) y :=
  T3TypeFourTower.exists_generator_of_step p (generatorStepStatement_holds p) k' L hkc hkp hkt hT hs

end Step

universe u

/-- **Theorem A as a named statement** (Volume 9, Theorem 7.13.29 of the handbook). The statement `T3TypeFourSplit.TypeFourGeneratorStatement p` holds for each `p`. It is the hypothesis `hA` of Theorem B, so Theorem B no longer needs it. -/
theorem typeFourGeneratorStatement_holds (p : ℕ) :
    T3TypeFourSplit.TypeFourGeneratorStatement.{u} p :=
  T3TypeFourTower.typeFourGeneratorStatement_of_step fun hp _ _ _ _ _ _ _ =>
    haveI : Fact p.Prime := ⟨hp⟩
    generatorStepStatement_holds p

end T3TypeFourGenerator

end Singularity
