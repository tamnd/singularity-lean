/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Valuation.Abhyankar
import Singularity.Monomialization.Valuation.Structure

/-!
# The rank one valuation below a valuation of a function field

Proposition 13.5.1 of Volume 10 of the handbook. Let `K / k` be a function field and let `v` be a valuation of `K` trivial on `k`, of rank `r ≥ 1`. Then `O_v` has a smallest nonzero prime `𝔮`, the localization `O_w = (O_v)_𝔮` is a valuation ring of rank one that contains every valuation ring `O' ⊇ O_v` other than `K`, the image `O_v / 𝔮` of `O_v` in the residue field `κ_w` is a valuation ring of rank `r - 1` with residue field `κ_v`, and `trdeg_k κ_w ≤ trdeg_k K - 1`.

The valuation `v` is a point `V` of the Zariski-Riemann space `ZR(K/k)`, and the valuation ring `O_v` is `V.toValuationSubring`. The localization `(O_v)_𝔮` is Mathlib's `ValuationSubring.ofPrime`, and the ring `O_v / 𝔮` is `Singularity.ValuationSubring.reductionOfLE`, as in Proposition 4.1.4(d) (`Singularity.Monomialization.valuationSubring_composite`).

## Main results

* `Singularity.Monomialization.ringKrullDim_eq_natCard_overring_sub_one`: a valuation ring with finitely many valuation rings above it has Krull dimension their number minus one.
* `Singularity.Monomialization.exists_rank_of_ne_top`: Proposition 13.5.1(a), `1 ≤ r ≤ rr(v) ≤ trdeg_k K`, with `r` the rank and the Krull dimension of `O_v`.
* `Singularity.Monomialization.exists_smallest_prime_ne_bot`: Proposition 13.5.1(a), the smallest nonzero prime `𝔮` of `O_v`.
* `Singularity.Monomialization.le_ofPrime_of_ne_top`: Proposition 13.5.1(b), every valuation ring `O' ⊇ O_v` other than `K` lies in `O_w`.
* `Singularity.Monomialization.valuationResidueTrdeg_add_one_le`: Proposition 13.5.1(d), `trdeg_k κ_w + 1 ≤ trdeg_k K` for a valuation `w` of rank one.
* `Singularity.Monomialization.valuation_composite`: Proposition 13.5.1(b), (c) and (d) together.
-/

open IsLocalRing Cardinal

namespace Singularity.Monomialization

section Overring

variable {K : Type*} [Field K]

/-- The localization of a valuation ring `V` at a prime `P` is the field `K` if and only if `P = 0`. -/
theorem ofPrime_eq_top_iff {V : ValuationSubring K} (P : Ideal V) [P.IsPrime] :
    V.ofPrime P = ⊤ ↔ P = ⊥ := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have key : ∀ (S : ValuationSubring K) (hS : V ≤ S), S = ⊤ → V.idealOfLE S hS = ⊥ := by
      rintro S hS rfl
      exact V.idealOfLE_top
    rw [← V.idealOfLE_ofPrime P]
    exact key _ _ h
  · subst h
    exact V.ofPrime_bot

/-- Let `V` be a valuation ring of `K` with only finitely many valuation rings `S ⊇ V` of `K`. Then the Krull dimension of `V` is the number of these rings minus one. They are the localizations of `V` at its primes, by Mathlib's `ValuationSubring.primeSpectrumEquiv`. -/
theorem ringKrullDim_eq_natCard_overring_sub_one (V : ValuationSubring K)
    [Finite {S : ValuationSubring K // V ≤ S}] :
    ringKrullDim V = ((Nat.card {S : ValuationSubring K // V ≤ S} - 1 : ℕ) : WithBot ℕ∞) := by
  have : Finite (PrimeSpectrum V) := Finite.of_equiv _ V.primeSpectrumEquiv.symm
  rw [← Nat.card_congr V.primeSpectrumEquiv]
  exact krullDim_eq_natCard_sub_one fun P Q =>
    Std.Total.total (r := fun I J : Ideal V => I ≤ J) P.asIdeal Q.asIdeal

/-- **Proposition 13.5.1(b), the maximality.** Let `𝔮` be a prime of `V` that lies in every nonzero prime. Then every valuation ring `S ⊇ V` of `K` other than `K` lies in `V_𝔮`. -/
theorem le_ofPrime_of_ne_top {V : ValuationSubring K} {q : Ideal V} [q.IsPrime]
    (hq : ∀ P : Ideal V, P.IsPrime → P ≠ ⊥ → q ≤ P) {S : ValuationSubring K} (hVS : V ≤ S)
    (hS : S ≠ ⊤) : S ≤ V.ofPrime q := by
  have h0 : V.idealOfLE S hVS ≠ ⊥ := fun h =>
    hS ((V.ofPrime_idealOfLE S hVS).symm.trans ((ofPrime_eq_top_iff _).mpr h))
  exact (V.ofPrime_idealOfLE S hVS).symm.le.trans
    (V.ofPrime_le_of_le _ _ (hq _ inferInstance h0))

variable {V W : ValuationSubring K} [Finite {S : ValuationSubring K // V ≤ S}]

/-- Let `V ⊆ W` be valuation rings of `K` with `W ≠ K`, such that every valuation ring `S ⊇ V` other than `K` lies in `W`. If there are only finitely many valuation rings above `V`, then `W` has Krull dimension one. -/
theorem ringKrullDim_eq_one_of_forall_le (hVW : V ≤ W) (hW : W ≠ ⊤)
    (hmax : ∀ S : ValuationSubring K, V ≤ S → S ≠ ⊤ → S ≤ W) : ringKrullDim W = 1 := by
  have : Finite {S : ValuationSubring K // W ≤ S} :=
    Finite.of_injective (fun S => (⟨S.1, hVW.trans S.2⟩ : {S : ValuationSubring K // V ≤ S}))
      fun S T h => Subtype.ext (congrArg (fun x : {S : ValuationSubring K // V ≤ S} => x.1) h)
  have h2 : Nat.card {S : ValuationSubring K // W ≤ S} = 2 := by
    refine Nat.card_eq_two_iff.mpr
      ⟨⟨W, le_rfl⟩, ⟨⊤, le_top⟩, fun h => hW (congrArg Subtype.val h), ?_⟩
    refine Set.eq_univ_of_forall fun S => ?_
    by_cases hS : S.1 = ⊤
    · exact Or.inr (Subtype.ext hS)
    · exact Or.inl (Subtype.ext (le_antisymm (hmax _ (hVW.trans S.2) hS) S.2))
  rw [ringKrullDim_eq_natCard_overring_sub_one, h2]
  rfl

/-- Let `V ⊆ W` be valuation rings of `K` with `W ≠ K`, such that every valuation ring `S ⊇ V` other than `K` lies in `W`. If there are only finitely many valuation rings above `V`, then the image `V̄` of `V` in the residue field of `W` has Krull dimension one less than `V`. The valuation rings above `V̄` are the images of the valuation rings `S` with `V ⊆ S ⊆ W` (`Singularity.ValuationSubring.orderIsoReductionOfLE`), and these are all the valuation rings above `V` except `K`. -/
theorem ringKrullDim_reductionOfLE_add_one (hVW : V ≤ W) (hW : W ≠ ⊤)
    (hmax : ∀ S : ValuationSubring K, V ≤ S → S ≠ ⊤ → S ≤ W) :
    ringKrullDim (ValuationSubring.reductionOfLE hVW) + 1 = ringKrullDim V := by
  let e := ValuationSubring.orderIsoReductionOfLE W
  let A := {O : {O : ValuationSubring K // O ≤ W} // (⟨V, hVW⟩ : {O // O ≤ W}) ≤ O}
  let f : A ≃ {R : ValuationSubring (ResidueField W) // ValuationSubring.reductionOfLE hVW ≤ R} :=
    e.toEquiv.subtypeEquiv fun _ => e.le_iff_le.symm
  let g : {S : {S : ValuationSubring K // V ≤ S} // S ≠ ⟨⊤, le_top⟩} ≃ A :=
    { toFun := fun S => ⟨⟨S.1.1, hmax _ S.1.2 fun h => S.2 (Subtype.ext h)⟩, S.1.2⟩
      invFun := fun O => ⟨⟨O.1.1, O.2⟩, fun h => hW (top_le_iff.mp (by
        have h' : O.1.1 = ⊤ := congrArg Subtype.val h
        rw [← h']
        exact O.1.2))⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have : Finite A := Finite.of_equiv _ g
  have : Finite {R : ValuationSubring (ResidueField W) // ValuationSubring.reductionOfLE hVW ≤ R} :=
    Finite.of_equiv _ f
  have : Nonempty A := ⟨⟨⟨V, hVW⟩, le_rfl⟩⟩
  have hA : 1 ≤ Nat.card A := Nat.card_pos
  have hcV : Nat.card {S : ValuationSubring K // V ≤ S} = Nat.card A + 1 := by
    rw [← Nat.card_congr (Equiv.optionSubtypeNe (⟨⊤, le_top⟩ : {S : ValuationSubring K // V ≤ S})),
      Finite.card_option, Nat.card_congr g]
  rw [ringKrullDim_eq_natCard_overring_sub_one, ringKrullDim_eq_natCard_overring_sub_one V,
    ← Nat.card_congr f, hcV, Nat.add_sub_cancel, ← Nat.cast_add_one, Nat.sub_add_cancel hA]

end Overring

section FunctionField

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- Let `K / k` be a function field and `V` a valuation ring of `K` containing `k`. Then there are only finitely many valuation rings of `K` containing `V`: the rational rank of `V` is finite, so its value group has finitely many convex subgroups. -/
theorem finite_overring (hK : IsFunctionField k K) (V : ZariskiRiemann k K) :
    Finite {S : ValuationSubring K // V.toValuationSubring ≤ S} := by
  obtain ⟨r, hr⟩ := lt_aleph0.mp ((le_self_add.trans
    (valuationRationalRank_add_valuationResidueTrdeg_le V)).trans_lt
      (trdeg_lt_aleph0_of_isFunctionField hK))
  have := (IsConvexSubgroup.finite_and_card_le hr).1
  have : Finite (PrimeSpectrum V.toValuationSubring) :=
    Finite.of_equiv _ (primeSpectrumEquivConvexSubgroup _).symm
  exact Finite.of_equiv _ V.toValuationSubring.primeSpectrumEquiv

/-- **Proposition 13.5.1(a), the rank.** Let `K / k` be a function field and `v` a valuation of `K` trivial on `k` with `O_v ≠ K`. Then the rank `r` of `v` is a natural number with `1 ≤ r ≤ rr(v) ≤ trdeg_k K`, and `O_v` has Krull dimension `r`. The primes of `O_v` are totally ordered (Proposition 4.1.4(a), `Singularity.Monomialization.valuationSubring_basic`), so the nonzero primes form a chain `𝔭_1 ⊂ ⋯ ⊂ 𝔭_r`. -/
theorem exists_rank_of_ne_top (hK : IsFunctionField k K) (V : ZariskiRiemann k K)
    (hV : V.toValuationSubring ≠ ⊤) :
    ∃ r : ℕ, 1 ≤ r ∧ valuationRank V.toValuationSubring = r ∧
      ringKrullDim V.toValuationSubring = r ∧
      (r : Cardinal) ≤ valuationRationalRank V.toValuationSubring ∧
      valuationRationalRank V.toValuationSubring ≤ Algebra.trdeg k K := by
  have := finite_overring hK V
  have hrr := le_self_add.trans (valuationRationalRank_add_valuationResidueTrdeg_le V)
  have h2 : 1 < Nat.card {S : ValuationSubring K // V.toValuationSubring ≤ S} :=
    Finite.one_lt_card_iff_nontrivial.mpr
      (nontrivial_of_ne ⟨_, le_rfl⟩ ⟨⊤, le_top⟩ fun h => hV (congrArg Subtype.val h))
  obtain ⟨r, hr⟩ : ∃ r : ℕ, Nat.card {S : ValuationSubring K // V.toValuationSubring ≤ S} = r + 1 :=
    ⟨_, (Nat.sub_add_cancel h2.le).symm⟩
  have hdim := ringKrullDim_eq_natCard_overring_sub_one V.toValuationSubring
  rw [hr, Nat.add_sub_cancel] at hdim
  have hrank : valuationRank V.toValuationSubring = r := by
    have h : ((valuationRank V.toValuationSubring : ℕ∞) : WithBot ℕ∞) = ((r : ℕ∞) : WithBot ℕ∞) :=
      (ringKrullDim_eq_valuationRank _).symm.trans hdim
    exact WithBot.coe_injective h
  refine ⟨r, by omega, hrank, hdim, ?_, hrr⟩
  obtain ⟨m, hm⟩ := lt_aleph0.mp (hrr.trans_lt (trdeg_lt_aleph0_of_isFunctionField hK))
  have h := valuationRank_le_valuationRationalRank V.toValuationSubring
  rw [hrank, hm, toENat_nat] at h
  rw [hm]
  exact_mod_cast h

/-- **Proposition 13.5.1(a), the prime `𝔮`.** Let `K / k` be a function field and `v` a valuation of `K` trivial on `k` with `O_v ≠ K`. Then `O_v` has a smallest nonzero prime `𝔮`. -/
theorem exists_smallest_prime_ne_bot (hK : IsFunctionField k K) (V : ZariskiRiemann k K)
    (hV : V.toValuationSubring ≠ ⊤) :
    ∃ q : Ideal V.toValuationSubring, q.IsPrime ∧ q ≠ ⊥ ∧
      ∀ P : Ideal V.toValuationSubring, P.IsPrime → P ≠ ⊥ → q ≤ P := by
  have := finite_overring hK V
  have : Finite (PrimeSpectrum V.toValuationSubring) :=
    Finite.of_equiv _ V.toValuationSubring.primeSpectrumEquiv.symm
  have hm : maximalIdeal V.toValuationSubring ≠ ⊥ := fun h =>
    hV (V.toValuationSubring.ofPrime_top.symm.trans ((ofPrime_eq_top_iff _).mpr h))
  obtain ⟨q, hq⟩ := exists_minimal_of_wellFoundedLT
    (fun P : PrimeSpectrum V.toValuationSubring => P.asIdeal ≠ ⊥) ⟨⟨_, (maximalIdeal.isMaximal _).isPrime⟩, hm⟩
  refine ⟨q.asIdeal, q.2, hq.1, fun P hP hP0 => ?_⟩
  rcases Std.Total.total (r := fun I J : Ideal V.toValuationSubring => I ≤ J) q.asIdeal P with h | h
  · exact h
  · exact hq.2 (y := ⟨P, hP⟩) hP0 h

/-- **Proposition 13.5.1(d).** Let `K / k` be a function field and `w` a valuation of `K` trivial on `k` of rank one. Then `trdeg_k κ_w + 1 ≤ trdeg_k K`: the rational rank of `w` is at least its rank `1` (Proposition 4.1.4(c)), and Abhyankar's inequality, Theorem 4.3.2, gives `rr(w) + trdeg_k κ_w ≤ trdeg_k K`. -/
theorem valuationResidueTrdeg_add_one_le (W : ZariskiRiemann k K)
    (hW : ringKrullDim W.toValuationSubring = 1) :
    valuationResidueTrdeg W + 1 ≤ Algebra.trdeg k K := by
  have hrank : valuationRank W.toValuationSubring = 1 :=
    WithBot.coe_eq_one.mp ((ringKrullDim_eq_valuationRank _).symm.trans hW)
  have h := valuationRank_le_valuationRationalRank W.toValuationSubring
  rw [hrank] at h
  have h1 : 1 ≤ valuationRationalRank W.toValuationSubring :=
    Cardinal.one_le_iff_ne_zero.mpr fun h0 => by simp [h0] at h
  rw [add_comm]
  exact (add_le_add h1 le_rfl).trans (valuationRationalRank_add_valuationResidueTrdeg_le W)

/-- **Proposition 13.5.1.** Let `K / k` be a function field, `v` a valuation of `K` trivial on `k`, and `𝔮` the smallest nonzero prime of `O_v` (part (a), `Singularity.Monomialization.exists_smallest_prime_ne_bot`). Let `O_w = (O_v)_𝔮`.

1. Part (b). `O_w` has Krull dimension one, so `w` has rank one. The maximal ideal of `O_w` meets `O_v` in `𝔮`. Every valuation ring `O' ⊇ O_v` of `K` other than `K` lies in `O_w`.
2. Part (c). The image `O_v / 𝔮` of `O_v` in `κ_w` is a valuation ring of `κ_w` of Krull dimension one less than `O_v`, that is, of rank `r - 1`. Its residue field is `κ_v`, and `O_v` is the preimage of `O_v / 𝔮` under the residue map of `O_w`.
3. Part (d). `w` is trivial on `k` and `trdeg_k κ_w + 1 ≤ trdeg_k K`. -/
theorem valuation_composite (hK : IsFunctionField k K) (V : ZariskiRiemann k K)
    {q : Ideal V.toValuationSubring} [q.IsPrime] (hq0 : q ≠ ⊥)
    (hq : ∀ P : Ideal V.toValuationSubring, P.IsPrime → P ≠ ⊥ → q ≤ P) :
    ringKrullDim (V.toValuationSubring.ofPrime q) = 1 ∧
      V.toValuationSubring.idealOfLE _ (V.toValuationSubring.le_ofPrime q) = q ∧
      (∀ S : ValuationSubring K, V.toValuationSubring ≤ S → S ≠ ⊤ →
        S ≤ V.toValuationSubring.ofPrime q) ∧
      ringKrullDim (ValuationSubring.reductionOfLE (V.toValuationSubring.le_ofPrime q)) + 1 =
        ringKrullDim V.toValuationSubring ∧
      Nonempty (ResidueField V.toValuationSubring ≃+*
        ResidueField (ValuationSubring.reductionOfLE (V.toValuationSubring.le_ofPrime q))) ∧
      (∀ x : V.toValuationSubring.ofPrime q,
        residue _ x ∈ ValuationSubring.reductionOfLE (V.toValuationSubring.le_ofPrime q) ↔
          (x : K) ∈ V.toValuationSubring) ∧
      valuationResidueTrdeg (ZariskiRiemann.mk (V.toValuationSubring.ofPrime q) fun a =>
        V.toValuationSubring.le_ofPrime q (V.algebraMap_mem a)) + 1 ≤ Algebra.trdeg k K := by
  have := finite_overring hK V
  have hW : V.toValuationSubring.ofPrime q ≠ ⊤ := fun h => hq0 ((ofPrime_eq_top_iff q).mp h)
  have hmax : ∀ S : ValuationSubring K, V.toValuationSubring ≤ S → S ≠ ⊤ →
      S ≤ V.toValuationSubring.ofPrime q := fun _ => le_ofPrime_of_ne_top hq
  have hdim := ringKrullDim_eq_one_of_forall_le (V.toValuationSubring.le_ofPrime q) hW hmax
  exact ⟨hdim, V.toValuationSubring.idealOfLE_ofPrime q, hmax,
    ringKrullDim_reductionOfLE_add_one _ hW hmax,
    ⟨ValuationSubring.residueFieldEquivReductionOfLE _⟩,
    ValuationSubring.residue_mem_reductionOfLE_iff _, valuationResidueTrdeg_add_one_le _ hdim⟩

end FunctionField

end Singularity.Monomialization
