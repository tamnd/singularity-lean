/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.Chevalley
import Singularity.Valuation.T1HahnRepresentative
import Singularity.Valuation.T1Henselization

/-!
# The Hahn embedding of the henselization

This file is part of the Lean proof of Target T1 (milestone S10). It proves the hypothesis `Singularity.HahnBaseEmbedding` (H1) of `Singularity/Valuation/T1HahnRepresentative.lean` for the henselization `K = B^h` of the rational function field `B = k(x_1, ..., x_m)` with a monomial valuation of rank one. This is A9.5 and A9.7 of the transcript.

Let `Γ'` be an archimedean ordered group. Mathlib has the Hahn field `k((Γ'))` and its valuation, but it does not prove that the Hahn field is henselian. This file does not use the full Hahn field. It uses the subfield `LF` of the locally finite Hahn series (`Singularity.locallyFiniteSubfield`): the series with only finitely many exponents below each bound. The rational functions go into `LF` (`Singularity.hahnLocallyFinite_rationalHahn`).

## Main definitions

* `Singularity.locallyFiniteSubfield Γ' k`: the field `LF` of the locally finite Hahn series.
* `Singularity.locallyFiniteValuationSubring Γ' k`: the valuation ring of `LF`, the series of order at least `0`.
* `Singularity.hahnClosureValuationSubring Γ' k`: a valuation ring `W` of the algebraic closure `Ω` of `LF` with `W ∩ LF` the valuation ring of `LF`.
* `Singularity.hahnHenselization ψ0`: for a field `F` with a ring homomorphism `ψ0 : F → LF`, the henselization of `F` in `Ω` for `W`. It is `Singularity.henselizationOver` of `Singularity/Valuation/T1Henselization.lean`.
* `Singularity.hahnHenselizationEmbedding ψ0`: the embedding of the henselization into `k((Γ'))`.
* `Singularity.charValuation χ hχ`: the valuation `f ↦ χ (order f)` of `k((Γ'))` for an order reversing character `χ : Γ' → Γ₀`.
* `Singularity.t1Base k ε`: the henselization of `B = k(x)` in `Ω`, with `x_i ↦ t ^ (ε e_i)`. Its valuation is `Singularity.t1Valuation k ε χ hχ`, its coefficients are `Singularity.t1Coeff k ε` and its Laurent monomials are `Singularity.t1Monomial k ε`.

## Main results

* `Singularity.henselianLocalRing_locallyFiniteValuationSubring`: **the field of locally finite Hahn series is henselian**. Let `c ≠ 0` be in the maximal ideal. The valuation ring is complete for the `c`-adic topology, because a limit of locally finite series is locally finite. Then the Hensel lemma of Mathlib (`IsAdicComplete.henselianRing`, Newton iteration) applies with `c = f(a₀)`.
* `Singularity.hahnHenselization_le_fieldRange`: the henselization of `F` lies in `LF`. This is the minimality of the henselization (`Singularity.henselizationOver_le` of #527), because `LF` is henselian.
* `Singularity.hahnLocallyFinite_hahnHenselizationEmbedding`: **local finiteness** (A9.7). The image of each element of the henselization is locally finite.
* `Singularity.mem_hahnClosureValuationSubring_iff_orderTop`: the embedding keeps the valuation. An element `y` of the henselization is in `W` if and only if its image has order at least `0`.
* `Singularity.t1HahnBaseEmbedding`: **H1 holds** for `K = B^h`. It is a `Singularity.HahnBaseEmbedding` for the valuation `Singularity.t1Valuation k ε χ hχ`.
* `Singularity.valuationSubring_t1Valuation` and `Singularity.henselianLocalRing_t1Valuation`: the valuation ring of `Singularity.t1Valuation k ε χ hχ` is `W ∩ K`, and it is henselian. So `K` with this valuation is the henselization of `B` for the monomial valuation (`Singularity.t1Valuation_t1Of`).
* `Singularity.exists_hahnRepresentative_t1Base` and `Singularity.tie_value_mem_pGroup_of_t1Base`: `Singularity.exists_hahnRepresentative` and `Singularity.tie_value_mem_pGroup_of_hahnBase` for `K = B^h` without the hypothesis `HahnBaseEmbedding`.

## The presentation of `K`

The T1 chain can use `K = Singularity.t1Base k ε`: the henselization (`Singularity.henselizationOver` of #527) of `B = k(x)` inside `Ω`, the algebraic closure of `LF`, for the valuation ring `W`. The field `B` goes into `Ω` by `x_i ↦ t ^ (ε e_i)`. The valuation of `K` is the restriction of the order of `k((Γ'))`, with values in `Γ₀` through the character `χ`. In mathematics a henselization is unique up to a valued isomorphism, but this file and #527 do not prove this uniqueness in Lean. So a T1 chain that uses this file must take `K = Singularity.t1Base k ε` and build `N` and `L` over this `K`.

## What is not proved

* The hypothesis `IsTranscendentalApproximationType` (H2) stays a hypothesis.
* The other hypotheses of `Singularity.tie_value_mem_pGroup_of_hahnBase` stay hypotheses: the graded `p`-basis, the immediate extension, the tie data, the approximants and the distance of `f(t)`.
* The character `χ : Γ' → Γ₀` is a parameter. It must reverse the order, and its values must go below each positive element of `Γ₀`. This holds when the image of `χ` is coinitial in `Γ₀`.
* Target T1 is not proved. Local uniformization in characteristic `p` in dimension 4 or more is open, and this file does not prove it.

## References

* The handbook, Volume 9, Chapter 3, Definition 3.58.2, and Chapter 4, Section 4.4.
* I. Kaplansky, Maximal fields with valuations, Duke Math. J. 9 (1942).
-/

open Finset Polynomial IsLocalRing

namespace Singularity

section WellFounded

variable {Γ' : Type*} [LinearOrder Γ']

/-- A locally finite set is well founded: a strictly decreasing sequence in `s` stays in the finite set `s ∩ (-∞, f 0]`. -/
theorem SetLocallyFinite.isWF {s : Set Γ'} (hs : SetLocallyFinite s) : s.IsWF := by
  rw [Set.isWF_iff_no_descending_seq]
  intro f hf hmem
  apply Set.infinite_range_of_injective hf.injective
  refine (hs (f 0)).subset ?_
  rintro _ ⟨n, rfl⟩
  exact ⟨hmem n, Set.mem_Iic.2 (hf.antitone (Nat.zero_le n))⟩

/-- A locally finite set is partially well ordered. -/
theorem SetLocallyFinite.isPWO {s : Set Γ'} (hs : SetLocallyFinite s) : s.IsPWO :=
  Set.isPWO_iff_isWF.2 hs.isWF

end WellFounded

section HahnOrder

variable {Γ' k : Type*} [AddCommGroup Γ'] [LinearOrder Γ'] [IsOrderedAddMonoid Γ'] [Field k]

/-- The order of the inverse of a nonzero Hahn series is the negative of its order. -/
theorem hahn_order_inv {f : HahnSeries Γ' k} (hf : f ≠ 0) : f⁻¹.order = -f.order := by
  have h := HahnSeries.order_mul (inv_ne_zero hf) hf
  rw [inv_mul_cancel₀ hf, HahnSeries.order_one] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- If a Hahn series has order at most `0`, then its inverse has order at least `0`. -/
theorem hahn_orderTop_inv_nonneg {f : HahnSeries Γ' k} (hf : f.orderTop ≤ 0) :
    0 ≤ f⁻¹.orderTop := by
  rcases eq_or_ne f 0 with rfl | h0
  · rw [inv_zero, HahnSeries.orderTop_zero]
    exact le_top
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero h0, ← WithTop.coe_zero, WithTop.coe_le_coe] at hf
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero (inv_ne_zero h0), hahn_order_inv h0,
    ← WithTop.coe_zero, WithTop.coe_le_coe]
  exact neg_nonneg.2 hf

/-- The order of the power `f ^ n` is `n` times the order of `f`. -/
theorem hahn_orderTop_pow {f : HahnSeries Γ' k} {δ : Γ'} (hf : f.orderTop = δ) (n : ℕ) :
    (f ^ n).orderTop = ((n • δ : Γ') : WithTop Γ') := by
  induction n with
  | zero => rw [pow_zero, HahnSeries.orderTop_one, zero_nsmul, WithTop.coe_zero]
  | succ n ih => rw [pow_succ, HahnSeries.orderTop_mul, ih, hf, succ_nsmul, WithTop.coe_add]

end HahnOrder

section LocallyFiniteField

variable {Γ' k : Type*} [AddCommGroup Γ'] [LinearOrder Γ'] [IsOrderedAddMonoid Γ'] [Archimedean Γ']
  [Field k]

/-- In an archimedean group, each element is less than a multiple of a positive element. -/
theorem hahn_exists_lt_nsmul {δ : Γ'} (hδ : 0 < δ) (j : Γ') : ∃ n : ℕ, j < n • δ := by
  obtain ⟨n, hn⟩ := Archimedean.arch j hδ
  exact ⟨n + 1, hn.trans_lt (by rw [succ_nsmul]; exact lt_add_of_pos_right _ hδ)⟩

variable (Γ' k) in
/-- **The field of locally finite Hahn series.** Let `Γ'` be archimedean. The locally finite Hahn series form a subfield `LF` of `k((Γ'))` (`Singularity.HahnLocallyFinite.inv`). -/
def locallyFiniteSubfield : Subfield (HahnSeries Γ' k) where
  carrier := {f | HahnLocallyFinite f}
  mul_mem' := HahnLocallyFinite.mul
  one_mem' := by
    show HahnLocallyFinite 1
    rw [← HahnSeries.single_zero_one]
    exact hahnLocallyFinite_single _ _
  add_mem' := HahnLocallyFinite.add
  zero_mem' := hahnLocallyFinite_of_finite (by simp)
  neg_mem' := HahnLocallyFinite.neg
  inv_mem' _ hf := HahnLocallyFinite.inv hf

/-- An element of `LF` is locally finite. -/
theorem hahnLocallyFinite_coe (a : locallyFiniteSubfield Γ' k) :
    HahnLocallyFinite (a : HahnSeries Γ' k) :=
  a.2

variable (Γ' k) in
/-- **The valuation ring of `LF`.** The locally finite Hahn series of order at least `0`. -/
def locallyFiniteValuationSubring : ValuationSubring (locallyFiniteSubfield Γ' k) where
  carrier := {f | 0 ≤ (f : HahnSeries Γ' k).orderTop}
  mul_mem' {a b} ha hb := by
    show 0 ≤ ((a : HahnSeries Γ' k) * (b : HahnSeries Γ' k)).orderTop
    rw [HahnSeries.orderTop_mul]
    exact add_nonneg ha hb
  one_mem' := (HahnSeries.orderTop_one (R := k) (Γ := Γ')).ge
  add_mem' {a b} ha hb := by
    show 0 ≤ ((a : HahnSeries Γ' k) + (b : HahnSeries Γ' k)).orderTop
    exact (le_min ha hb).trans HahnSeries.min_orderTop_le_orderTop_add
  zero_mem' := by
    show 0 ≤ (0 : HahnSeries Γ' k).orderTop
    rw [HahnSeries.orderTop_zero]
    exact le_top
  neg_mem' {a} ha := by
    show 0 ≤ (-(a : HahnSeries Γ' k)).orderTop
    rw [HahnSeries.orderTop_neg]
    exact ha
  mem_or_inv_mem' a := by
    rcases le_total 0 (a : HahnSeries Γ' k).orderTop with h | h
    · exact Or.inl h
    · exact Or.inr (hahn_orderTop_inv_nonneg h)

/-- An element of `LF` is in the valuation ring if and only if its order is at least `0`. -/
theorem mem_locallyFiniteValuationSubring {a : locallyFiniteSubfield Γ' k} :
    a ∈ locallyFiniteValuationSubring Γ' k ↔ 0 ≤ (a : HahnSeries Γ' k).orderTop :=
  Iff.rfl

/-- The Hahn series of an element of the valuation ring of `LF`. -/
noncomputable def lfHahn : locallyFiniteValuationSubring Γ' k →+* HahnSeries Γ' k :=
  (locallyFiniteSubfield Γ' k).subtype.comp (locallyFiniteValuationSubring Γ' k).subtype

/-- The Hahn series of `a` is `a`. -/
theorem lfHahn_apply (a : locallyFiniteValuationSubring Γ' k) :
    lfHahn a = ((a : locallyFiniteSubfield Γ' k) : HahnSeries Γ' k) :=
  rfl

/-- The map `lfHahn` is injective. -/
theorem lfHahn_injective : Function.Injective (lfHahn (Γ' := Γ') (k := k)) :=
  fun _ _ h => Subtype.ext (Subtype.ext h)

/-- An element of the valuation ring has order at least `0`. -/
theorem orderTop_lfHahn_nonneg (a : locallyFiniteValuationSubring Γ' k) :
    0 ≤ (lfHahn a).orderTop :=
  a.2

/-- An element of the valuation ring is locally finite. -/
theorem hahnLocallyFinite_lfHahn (a : locallyFiniteValuationSubring Γ' k) :
    HahnLocallyFinite (lfHahn a) :=
  hahnLocallyFinite_coe (a : locallyFiniteSubfield Γ' k)

/-- An element of the maximal ideal has positive order. -/
theorem orderTop_pos_of_mem_maximalIdeal {c : locallyFiniteValuationSubring Γ' k}
    (hc : c ∈ maximalIdeal (locallyFiniteValuationSubring Γ' k)) : 0 < (lfHahn c).orderTop := by
  refine lt_of_le_of_ne (orderTop_lfHahn_nonneg c) fun h => ?_
  rw [mem_maximalIdeal, mem_nonunits_iff] at hc
  apply hc
  have hne : lfHahn c ≠ 0 := fun h0 => by
    rw [h0, HahnSeries.orderTop_zero] at h
    exact absurd h (by simp)
  have hc0 : (c : locallyFiniteSubfield Γ' k) ≠ 0 := fun h0 => hne (by simp [lfHahn_apply, h0])
  have hinv : (c : locallyFiniteSubfield Γ' k)⁻¹ ∈ locallyFiniteValuationSubring Γ' k := by
    show 0 ≤ (((c : locallyFiniteSubfield Γ' k) : HahnSeries Γ' k)⁻¹).orderTop
    exact hahn_orderTop_inv_nonneg h.symm.le
  exact IsUnit.of_mul_eq_one ⟨_, hinv⟩ (Subtype.ext (mul_inv_cancel₀ hc0))

/-- `I • ⊤ = I` for an ideal `I`. -/
theorem ideal_smul_top_eq {R : Type*} [CommRing R] (I : Ideal R) :
    (I • ⊤ : Submodule R R) = I := by
  rw [← Ideal.one_eq_top, Ideal.smul_eq_mul, mul_one]

/-- **The powers of a principal ideal.** Let `c` have order `δ`. Then `y ∈ (c) ^ n` if and only if `y` has order at least `n • δ`. -/
theorem mem_span_singleton_pow_iff {c : locallyFiniteValuationSubring Γ' k} {δ : Γ'}
    (hc : (lfHahn c).orderTop = δ) (n : ℕ) (y : locallyFiniteValuationSubring Γ' k) :
    y ∈ Ideal.span {c} ^ n ↔ ((n • δ : Γ') : WithTop Γ') ≤ (lfHahn y).orderTop := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton']
  have hpow : (lfHahn (c ^ n)).orderTop = ((n • δ : Γ') : WithTop Γ') := by
    rw [map_pow]
    exact hahn_orderTop_pow hc n
  constructor
  · rintro ⟨a, rfl⟩
    rw [map_mul, HahnSeries.orderTop_mul, hpow]
    exact le_add_of_nonneg_left (orderTop_lfHahn_nonneg a)
  · intro h
    set z : locallyFiniteSubfield Γ' k := ((c ^ n : locallyFiniteValuationSubring Γ' k) :
      locallyFiniteSubfield Γ' k) with hz
    have hz0 : z ≠ 0 := by
      intro h0
      have h1 : lfHahn (c ^ n) = 0 := by simp [lfHahn_apply, ← hz, h0]
      rw [h1, HahnSeries.orderTop_zero] at hpow
      exact WithTop.top_ne_coe hpow
    have hq : lfHahn y = (((y : locallyFiniteSubfield Γ' k) * z⁻¹ : locallyFiniteSubfield Γ' k) :
        HahnSeries Γ' k) * lfHahn (c ^ n) := by
      rw [lfHahn_apply, lfHahn_apply, ← hz, ← Subfield.coe_mul, inv_mul_cancel_right₀ hz0]
    refine ⟨⟨(y : locallyFiniteSubfield Γ' k) * z⁻¹, ?_⟩, Subtype.ext (inv_mul_cancel_right₀ hz0 _)⟩
    rw [hq, HahnSeries.orderTop_mul, hpow] at h
    have h' : 0 + ((n • δ : Γ') : WithTop Γ') ≤
        ((((y : locallyFiniteSubfield Γ' k) * z⁻¹ : locallyFiniteSubfield Γ' k) :
          HahnSeries Γ' k)).orderTop + ((n • δ : Γ') : WithTop Γ') := by
      rwa [zero_add]
    exact (WithTop.add_le_add_iff_right WithTop.coe_ne_top).1 h'

/-- **The valuation ring is Hausdorff** for the `c`-adic topology, when `c` has positive order. -/
theorem isHausdorff_span_singleton {c : locallyFiniteValuationSubring Γ' k} {δ : Γ'}
    (hδ : 0 < δ) (hc : (lfHahn c).orderTop = δ) :
    IsHausdorff (Ideal.span {c}) (locallyFiniteValuationSubring Γ' k) where
  haus' y hy := by
    apply lfHahn_injective
    rw [map_zero]
    refine HahnSeries.ext (funext fun j => ?_)
    obtain ⟨n, hn⟩ := hahn_exists_lt_nsmul hδ j
    have h := hy n
    rw [SModEq.sub_mem, sub_zero, ideal_smul_top_eq, mem_span_singleton_pow_iff hc] at h
    rw [HahnSeries.coeff_zero]
    exact HahnSeries.coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.2 hn).trans_le h)

/-- **The valuation ring is precomplete** for the `c`-adic topology, when `c` has positive order. The coefficients of a Cauchy sequence are constant below each bound, and their limit is a locally finite series. -/
theorem isPrecomplete_span_singleton {c : locallyFiniteValuationSubring Γ' k} {δ : Γ'}
    (hδ : 0 < δ) (hc : (lfHahn c).orderTop = δ) :
    IsPrecomplete (Ideal.span {c}) (locallyFiniteValuationSubring Γ' k) where
  prec' f hf := by
    classical
    have hagree : ∀ {m n : ℕ}, m ≤ n → ∀ j : Γ', j < m • δ →
        (lfHahn (f n)).coeff j = (lfHahn (f m)).coeff j := by
      intro m n hmn j hj
      have h := hf hmn
      rw [SModEq.sub_mem, ideal_smul_top_eq, mem_span_singleton_pow_iff hc] at h
      have h0 := HahnSeries.coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.2 hj).trans_le h)
      rw [map_sub, HahnSeries.coeff_sub, sub_eq_zero] at h0
      exact h0.symm
    have hex := hahn_exists_lt_nsmul hδ
    let g : Γ' → k := fun j => (lfHahn (f (Nat.find (hex j)))).coeff j
    have hg : ∀ (n : ℕ) (j : Γ'), j < n • δ → g j = (lfHahn (f n)).coeff j := fun n j hj =>
      (hagree (Nat.find_min' (hex j) hj) j (Nat.find_spec (hex j))).symm
    have hlf : SetLocallyFinite (Function.support g) := by
      intro C
      obtain ⟨n, hn⟩ := hex C
      refine (hahnLocallyFinite_lfHahn (f n) C).subset ?_
      rintro j ⟨hj, hjC⟩
      refine ⟨?_, hjC⟩
      have hne : (lfHahn (f n)).coeff j ≠ 0 := by
        rw [← hg n j (lt_of_le_of_lt (Set.mem_Iic.1 hjC) hn)]
        exact hj
      exact hne
    let L : HahnSeries Γ' k := { coeff := g, isPWO_support' := hlf.isPWO }
    have hLO : 0 ≤ L.orderTop := by
      refine HahnSeries.le_orderTop_iff_forall.2 fun j hj => ?_
      have hj0 : j < (0 : ℕ) • δ := by
        rw [zero_nsmul]
        exact_mod_cast hj
      show g j = 0
      rw [hg 0 j hj0]
      exact HahnSeries.coeff_eq_zero_of_lt_orderTop (hj.trans_le (orderTop_lfHahn_nonneg (f 0)))
    have hLlf : HahnLocallyFinite L := hlf
    refine ⟨⟨⟨L, hLlf⟩, hLO⟩, fun n => ?_⟩
    rw [SModEq.sub_mem, ideal_smul_top_eq, mem_span_singleton_pow_iff hc]
    refine HahnSeries.le_orderTop_iff_forall.2 fun j hj => ?_
    rw [map_sub, HahnSeries.coeff_sub, sub_eq_zero]
    exact (hg n j (WithTop.coe_lt_coe.1 hj)).symm

/-- **The field of locally finite Hahn series is henselian.** Let `Γ'` be archimedean. Then the valuation ring of `LF` is a henselian local ring. Let `f` be monic with `f(a₀)` in the maximal ideal and `f'(a₀)` a unit. If `c = f(a₀) ≠ 0`, then the valuation ring is complete for the `c`-adic topology, and the Hensel lemma of Mathlib (`IsAdicComplete.henselianRing`) gives a root `a` with `a - a₀ ∈ (c)`. -/
instance henselianLocalRing_locallyFiniteValuationSubring :
    HenselianLocalRing (locallyFiniteValuationSubring Γ' k) :=
  { (inferInstance : IsLocalRing (locallyFiniteValuationSubring Γ' k)) with
    is_henselian := by
      intro f hf a₀ h₁ h₂
      by_cases h0 : f.eval a₀ = 0
      · exact ⟨a₀, h0, by rw [sub_self]; exact Ideal.zero_mem _⟩
      have hpos := orderTop_pos_of_mem_maximalIdeal h₁
      have hne : lfHahn (f.eval a₀) ≠ 0 := (map_ne_zero_iff _ lfHahn_injective).2 h0
      have hδ := HahnSeries.order_eq_orderTop_of_ne_zero hne
      rw [← hδ] at hpos
      have : IsAdicComplete (Ideal.span {f.eval a₀}) (locallyFiniteValuationSubring Γ' k) :=
        { toIsHausdorff := isHausdorff_span_singleton (WithTop.coe_pos.1 hpos) hδ.symm
          toIsPrecomplete := isPrecomplete_span_singleton (WithTop.coe_pos.1 hpos) hδ.symm }
      obtain ⟨a, ha, hsub⟩ := (IsAdicComplete.henselianRing _ (Ideal.span {f.eval a₀})).is_henselian
        f hf a₀ (Ideal.mem_span_singleton_self _) (h₂.map _)
      exact ⟨a, ha, (Ideal.span_singleton_le_iff_mem _).2 h₁ hsub⟩ }

end LocallyFiniteField

section Transfer

/-- **A henselian local ring is henselian after a ring isomorphism.** -/
theorem henselianLocalRing_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S)
    [HenselianLocalRing R] : HenselianLocalRing S := by
  have : Nontrivial S := e.symm.toEquiv.nontrivial
  have : IsLocalRing S := IsLocalRing.of_surjective' (e : R →+* S) e.surjective
  refine { (inferInstance : IsLocalRing S) with is_henselian := ?_ }
  intro f hf a₀ h₁ h₂
  let φ : S →+* R := e.symm
  have hφe : ∀ r, φ (e r) = r := e.symm_apply_apply
  have hunit : ∀ s, IsUnit (φ s) ↔ IsUnit s := isUnit_map_iff e.symm
  have hmax : ∀ s, s ∈ maximalIdeal S ↔ φ s ∈ maximalIdeal R := fun s => by
    rw [mem_maximalIdeal, mem_maximalIdeal, mem_nonunits_iff, mem_nonunits_iff, hunit]
  have heval : ∀ b, (f.map φ).eval (φ b) = φ (f.eval b) := fun b => by
    rw [eval_map, eval₂_at_apply]
  have hderiv : ∀ b, (derivative (f.map φ)).eval (φ b) = φ ((derivative f).eval b) := fun b => by
    rw [derivative_map, eval_map, eval₂_at_apply]
  obtain ⟨a, ha, has⟩ := HenselianLocalRing.is_henselian (f.map φ) (hf.map φ) (φ a₀)
    (by rw [heval, ← hmax]; exact h₁) (by rw [hderiv, hunit]; exact h₂)
  refine ⟨e a, ?_, ?_⟩
  · have h := ha
    rw [IsRoot, ← hφe a, heval] at h
    exact (map_eq_zero_iff φ e.symm.injective).1 h
  · rw [hmax, map_sub, hφe]
    exact has

/-- **The restrictions of a valuation ring along isomorphic fields are isomorphic.** Let `e : A ≃ B` be compatible with `j : A → Ω` and `j' : B → Ω`. Then `e` restricts to an isomorphism of `W ∩ A` with `W ∩ B`. -/
def comapRingEquiv {A B Ω : Type*} [Field A] [Field B] [Field Ω] (W : ValuationSubring Ω)
    (j : A →+* Ω) (j' : B →+* Ω) (e : A ≃+* B) (h : ∀ a, j' (e a) = j a) :
    W.comap j ≃+* W.comap j' where
  toFun a := ⟨e a.1, by rw [ValuationSubring.mem_comap, h]; exact a.2⟩
  invFun b := ⟨e.symm b.1, by rw [ValuationSubring.mem_comap, ← h, e.apply_symm_apply]; exact b.2⟩
  left_inv a := Subtype.ext (e.symm_apply_apply a.1)
  right_inv b := Subtype.ext (e.apply_symm_apply b.1)
  map_mul' a b := Subtype.ext (map_mul e a.1 b.1)
  map_add' a b := Subtype.ext (map_add e a.1 b.1)

end Transfer

section Closure

variable {Γ' k : Type*} [AddCommGroup Γ'] [LinearOrder Γ'] [IsOrderedAddMonoid Γ'] [Archimedean Γ']
  [Field k]

variable (Γ' k) in
/-- The algebraic closure `Ω` of the field `LF` of locally finite Hahn series. -/
abbrev HahnClosure : Type _ :=
  AlgebraicClosure (locallyFiniteSubfield Γ' k)

variable (Γ' k) in
/-- A valuation ring `W` of `Ω` with `W ∩ LF` the valuation ring of `LF` (Chevalley, `Singularity.ValuationSubring.exists_comap_eq`). -/
noncomputable def hahnClosureValuationSubring : ValuationSubring (HahnClosure Γ' k) :=
  Classical.choose (ValuationSubring.exists_comap_eq (L := HahnClosure Γ' k)
    (locallyFiniteValuationSubring Γ' k))

/-- `W ∩ LF` is the valuation ring of `LF`. -/
theorem comap_hahnClosureValuationSubring :
    (hahnClosureValuationSubring Γ' k).comap
        (algebraMap (locallyFiniteSubfield Γ' k) (HahnClosure Γ' k)) =
      locallyFiniteValuationSubring Γ' k :=
  Classical.choose_spec (ValuationSubring.exists_comap_eq (L := HahnClosure Γ' k)
    (locallyFiniteValuationSubring Γ' k))

/-- An element of `LF` is in `W` if and only if its order is at least `0`. -/
theorem mem_hahnClosureValuationSubring_iff (a : locallyFiniteSubfield Γ' k) :
    algebraMap (locallyFiniteSubfield Γ' k) (HahnClosure Γ' k) a ∈ hahnClosureValuationSubring Γ' k ↔
      0 ≤ (a : HahnSeries Γ' k).orderTop := by
  rw [← ValuationSubring.mem_comap, comap_hahnClosureValuationSubring,
    mem_locallyFiniteValuationSubring]

/-- The valuation ring `W ∩ LF` is henselian. -/
instance henselianLocalRing_comap_hahnClosureValuationSubring :
    HenselianLocalRing ((hahnClosureValuationSubring Γ' k).comap
      (algebraMap (locallyFiniteSubfield Γ' k) (HahnClosure Γ' k))) := by
  rw [comap_hahnClosureValuationSubring]
  infer_instance

end Closure

section Henselization

variable {Γ' k : Type*} [AddCommGroup Γ'] [LinearOrder Γ'] [IsOrderedAddMonoid Γ'] [Archimedean Γ']
  [Field k] {F : Type*} [Field F] (ψ0 : F →+* locallyFiniteSubfield Γ' k)

/-- The `F`-algebra structure of `Ω` from `ψ0 : F → LF`. -/
noncomputable abbrev hahnAlgebra : Algebra F (HahnClosure Γ' k) :=
  ((algebraMap (locallyFiniteSubfield Γ' k) (HahnClosure Γ' k)).comp ψ0).toAlgebra

/-- **The henselization of `F` in `Ω`.** It is `Singularity.henselizationOver` of #527 for the valuation ring `W` of `Ω`, with `F → Ω` given by `ψ0`. -/
noncomputable def hahnHenselization : Subfield (HahnClosure Γ' k) :=
  letI := hahnAlgebra ψ0
  (henselizationOver (F := F) (hahnClosureValuationSubring Γ' k)).toSubfield

/-- The image of `F` is in its henselization. -/
theorem algebraMap_mem_hahnHenselization (b : F) :
    algebraMap (locallyFiniteSubfield Γ' k) (HahnClosure Γ' k) (ψ0 b) ∈ hahnHenselization ψ0 := by
  let _ := hahnAlgebra ψ0
  exact (henselizationOver (F := F) (hahnClosureValuationSubring Γ' k)).algebraMap_mem b

/-- **The henselization is henselian.** The valuation ring `W ∩ F^h` is a henselian local ring. -/
theorem henselianLocalRing_hahnHenselization :
    HenselianLocalRing ((hahnClosureValuationSubring Γ' k).comap (hahnHenselization ψ0).subtype) := by
  let _ := hahnAlgebra ψ0
  exact henselianLocalRing_henselizationOver (F := F) (hahnClosureValuationSubring Γ' k)

/-- **The henselization lies in `LF`** (A9.5). The field `LF` is henselian, so it contains the henselization of `F` by the minimality of the henselization (`Singularity.henselizationOver_le`). -/
theorem hahnHenselization_le_fieldRange :
    hahnHenselization ψ0 ≤ (algebraMap (locallyFiniteSubfield Γ' k) (HahnClosure Γ' k)).fieldRange := by
  let _ := hahnAlgebra ψ0
  let j := algebraMap (locallyFiniteSubfield Γ' k) (HahnClosure Γ' k)
  let E : IntermediateField F (HahnClosure Γ' k) :=
    j.fieldRange.toIntermediateField fun b => RingHom.mem_fieldRange.2 ⟨ψ0 b, rfl⟩
  let e : locallyFiniteSubfield Γ' k ≃+* E :=
    RingEquiv.ofBijective (j.codRestrict E fun a => RingHom.mem_fieldRange.2 ⟨a, rfl⟩)
      ⟨fun a b hab => j.injective (congrArg Subtype.val hab), fun y => by
        obtain ⟨a, ha⟩ := RingHom.mem_fieldRange.1 (show (y : HahnClosure Γ' k) ∈ j.fieldRange from y.2)
        exact ⟨a, Subtype.ext ha⟩⟩
  have : HenselianLocalRing ((hahnClosureValuationSubring Γ' k).comap (algebraMap E (HahnClosure Γ' k))) :=
    henselianLocalRing_of_ringEquiv
      (comapRingEquiv (hahnClosureValuationSubring Γ' k) j (algebraMap E (HahnClosure Γ' k)) e
        fun _ => rfl)
  have hle := henselizationOver_le (F := F) (hahnClosureValuationSubring Γ' k) E
  exact fun y hy => hle hy

/-- The inclusion of `F` in its henselization. -/
noncomputable def hahnHenselizationOf : F →+* hahnHenselization ψ0 :=
  ((algebraMap (locallyFiniteSubfield Γ' k) (HahnClosure Γ' k)).comp ψ0).codRestrict _
    (algebraMap_mem_hahnHenselization ψ0)

/-- The inclusion of `F` is `ψ0` followed by `LF → Ω`. -/
theorem coe_hahnHenselizationOf (b : F) :
    (hahnHenselizationOf ψ0 b : HahnClosure Γ' k) =
      algebraMap (locallyFiniteSubfield Γ' k) (HahnClosure Γ' k) (ψ0 b) :=
  rfl

/-- The map from the henselization to `LF`: the inverse of `LF → Ω` on the henselization. -/
noncomputable def hahnHenselizationToLF : hahnHenselization ψ0 →+* locallyFiniteSubfield Γ' k :=
  ((algebraMap (locallyFiniteSubfield Γ' k) (HahnClosure Γ' k)).rangeRestrictFieldEquiv.symm :
      _ →+* locallyFiniteSubfield Γ' k).comp
    (Subfield.inclusion (hahnHenselization_le_fieldRange ψ0))

/-- The element `y` of the henselization is the image in `Ω` of its image in `LF`. -/
theorem algebraMap_hahnHenselizationToLF (y : hahnHenselization ψ0) :
    algebraMap (locallyFiniteSubfield Γ' k) (HahnClosure Γ' k) (hahnHenselizationToLF ψ0 y) = y :=
  RingHom.rangeRestrictFieldEquiv_apply_symm_apply _ _

/-- The map to `LF` extends `ψ0`. -/
theorem hahnHenselizationToLF_of (b : F) :
    hahnHenselizationToLF ψ0 (hahnHenselizationOf ψ0 b) = ψ0 b :=
  (algebraMap (locallyFiniteSubfield Γ' k) (HahnClosure Γ' k)).injective
    ((algebraMap_hahnHenselizationToLF ψ0 _).trans (coe_hahnHenselizationOf ψ0 b))

/-- **The Hahn embedding of the henselization.** The ring homomorphism `F^h → k((Γ'))`. -/
noncomputable def hahnHenselizationEmbedding : hahnHenselization ψ0 →+* HahnSeries Γ' k :=
  (locallyFiniteSubfield Γ' k).subtype.comp (hahnHenselizationToLF ψ0)

/-- The embedding of `y` is the Hahn series of its image in `LF`. -/
theorem hahnHenselizationEmbedding_apply (y : hahnHenselization ψ0) :
    hahnHenselizationEmbedding ψ0 y = (hahnHenselizationToLF ψ0 y : HahnSeries Γ' k) :=
  rfl

/-- The embedding extends `ψ0`. -/
theorem hahnHenselizationEmbedding_of (b : F) :
    hahnHenselizationEmbedding ψ0 (hahnHenselizationOf ψ0 b) = (ψ0 b : HahnSeries Γ' k) := by
  rw [hahnHenselizationEmbedding_apply, hahnHenselizationToLF_of]

/-- **Local finiteness of the henselization** (A9.7). The image of each element of the henselization is locally finite. -/
theorem hahnLocallyFinite_hahnHenselizationEmbedding (y : hahnHenselization ψ0) :
    HahnLocallyFinite (hahnHenselizationEmbedding ψ0 y) :=
  hahnLocallyFinite_coe _

/-- **The embedding keeps the valuation ring.** An element `y` of the henselization is in `W` if and only if its Hahn series has order at least `0`. -/
theorem mem_hahnClosureValuationSubring_iff_orderTop (y : hahnHenselization ψ0) :
    (y : HahnClosure Γ' k) ∈ hahnClosureValuationSubring Γ' k ↔
      0 ≤ (hahnHenselizationEmbedding ψ0 y).orderTop := by
  rw [← algebraMap_hahnHenselizationToLF ψ0 y]
  exact mem_hahnClosureValuationSubring_iff _

end Henselization

section CharValuation

variable {Γ' k Γ₀ : Type*} [AddCommGroup Γ'] [LinearOrder Γ'] [IsOrderedAddMonoid Γ'] [Field k]
  [LinearOrderedCommGroupWithZero Γ₀]

open scoped Classical in
/-- The value `χ (order f)` of a nonzero Hahn series, and `0` for `f = 0`. -/
noncomputable def charValue (χ : AddChar Γ' Γ₀) (f : HahnSeries Γ' k) : Γ₀ :=
  if f = 0 then 0 else χ f.order

omit [IsOrderedAddMonoid Γ'] in
/-- The value of `0` is `0`. -/
@[simp]
theorem charValue_zero (χ : AddChar Γ' Γ₀) : charValue χ (0 : HahnSeries Γ' k) = 0 := by
  simp [charValue]

omit [IsOrderedAddMonoid Γ'] in
/-- The value of a nonzero Hahn series is `χ` of its order. -/
theorem charValue_of_ne (χ : AddChar Γ' Γ₀) {f : HahnSeries Γ' k} (hf : f ≠ 0) :
    charValue χ f = χ f.order := by
  simp [charValue, hf]

/-- **The valuation of the Hahn field from a character.** Let `χ : Γ' → Γ₀` be an additive character that reverses the order. Then `f ↦ χ (order f)` is a valuation of `k((Γ'))`. -/
noncomputable def charValuation (χ : AddChar Γ' Γ₀) (hχ : ∀ g g' : Γ', g ≤ g' ↔ χ g' ≤ χ g) :
    Valuation (HahnSeries Γ' k) Γ₀ where
  toFun := charValue χ
  map_zero' := charValue_zero χ
  map_one' := by
    rw [charValue_of_ne χ one_ne_zero, HahnSeries.order_one, AddChar.map_zero_eq_one]
  map_mul' f g := by
    rcases eq_or_ne f 0 with rfl | hf
    · simp
    rcases eq_or_ne g 0 with rfl | hg
    · simp
    rw [charValue_of_ne χ (mul_ne_zero hf hg), charValue_of_ne χ hf, charValue_of_ne χ hg,
      HahnSeries.order_mul hf hg, AddChar.map_add_eq_mul]
  map_add_le_max' f g := by
    rcases eq_or_ne (f + g) 0 with hfg | hfg
    · rw [hfg, charValue_zero]
      exact zero_le
    rcases eq_or_ne f 0 with rfl | hf
    · simp
    rcases eq_or_ne g 0 with rfl | hg
    · simp
    rw [charValue_of_ne χ hfg, charValue_of_ne χ hf, charValue_of_ne χ hg]
    have hmin := HahnSeries.min_order_le_order_add hfg
    rcases le_total f.order g.order with h | h
    · rw [min_eq_left h] at hmin
      exact ((hχ _ _).1 hmin).trans (le_max_left _ _)
    · rw [min_eq_right h] at hmin
      exact ((hχ _ _).1 hmin).trans (le_max_right _ _)

/-- The valuation from `χ` is `charValue χ`. -/
theorem charValuation_apply (χ : AddChar Γ' Γ₀) (hχ : ∀ g g' : Γ', g ≤ g' ↔ χ g' ≤ χ g)
    (f : HahnSeries Γ' k) : charValuation χ hχ f = charValue χ f :=
  rfl

/-- A Hahn series has value at most `1` if and only if its order is at least `0`. -/
theorem charValuation_le_one_iff (χ : AddChar Γ' Γ₀) (hχ : ∀ g g' : Γ', g ≤ g' ↔ χ g' ≤ χ g)
    (f : HahnSeries Γ' k) : charValuation χ hχ f ≤ 1 ↔ 0 ≤ f.orderTop := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  rw [charValuation_apply, charValue_of_ne χ hf, ← HahnSeries.order_eq_orderTop_of_ne_zero hf,
    ← WithTop.coe_zero, WithTop.coe_le_coe, ← AddChar.map_zero_eq_one χ, ← hχ 0 f.order]

end CharValuation

section HenselizationValuation

variable {Γ' k Γ₀ : Type*} [AddCommGroup Γ'] [LinearOrder Γ'] [IsOrderedAddMonoid Γ'] [Archimedean Γ']
  [Field k] [LinearOrderedCommGroupWithZero Γ₀] {F : Type*} [Field F]
  (ψ0 : F →+* locallyFiniteSubfield Γ' k) (χ : AddChar Γ' Γ₀)
  (hχ : ∀ g g' : Γ', g ≤ g' ↔ χ g' ≤ χ g)

/-- The valuation of the henselization: the valuation `charValuation χ hχ` of its Hahn series. -/
noncomputable def hahnHenselizationValuation : Valuation (hahnHenselization ψ0) Γ₀ :=
  (charValuation χ hχ).comap (hahnHenselizationEmbedding ψ0)

/-- **The valuation of the henselization is the valuation of `W`.** The valuation ring of `hahnHenselizationValuation ψ0 χ hχ` is `W ∩ F^h`. -/
theorem valuationSubring_hahnHenselizationValuation :
    (hahnHenselizationValuation ψ0 χ hχ).valuationSubring =
      (hahnClosureValuationSubring Γ' k).comap (hahnHenselization ψ0).subtype := by
  ext y
  exact (charValuation_le_one_iff χ hχ _).trans (mem_hahnClosureValuationSubring_iff_orderTop ψ0 y).symm

/-- The valuation ring of `hahnHenselizationValuation ψ0 χ hχ` is henselian. -/
theorem henselianLocalRing_hahnHenselizationValuation :
    HenselianLocalRing (hahnHenselizationValuation ψ0 χ hχ).valuationSubring := by
  rw [valuationSubring_hahnHenselizationValuation]
  exact henselianLocalRing_hahnHenselization ψ0

end HenselizationValuation

section T1

variable {σ k Γ' Γ₀ : Type*} [Field k] [AddCommGroup Γ'] [LinearOrder Γ'] [IsOrderedAddMonoid Γ']
  [LinearOrderedCommGroupWithZero Γ₀]

/-- The exponent of the variable `x_i` in the Hahn field: the image of the unit vector `e_i`. -/
def monomialExponent [DecidableEq σ] (ε : (σ → ℤ) ≃+ Γ') (i : σ) : Γ' :=
  ε (Pi.single i 1)

omit [LinearOrder Γ'] [IsOrderedAddMonoid Γ'] in
/-- The weight of a monomial `x ^ d` is `ε d`. -/
theorem weight_monomialExponent [DecidableEq σ] (ε : (σ → ℤ) ≃+ Γ') (d : σ →₀ ℕ) :
    Finsupp.weight (monomialExponent ε) d = ε (fun i => (d i : ℤ)) := by
  have h : (fun i => (d i : ℤ)) = ∑ i ∈ d.support, (d i : ℤ) • (Pi.single i 1 : σ → ℤ) := by
    funext j
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    split_ifs with hj
    · rfl
    · rw [Finsupp.mem_support_iff, not_not] at hj
      rw [hj, Nat.cast_zero]
  rw [h, map_sum, Finsupp.weight_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, natCast_zsmul]
  rfl

omit [LinearOrder Γ'] [IsOrderedAddMonoid Γ'] in
/-- The weights of the monomials are distinct. -/
theorem weight_monomialExponent_injective [DecidableEq σ] (ε : (σ → ℤ) ≃+ Γ') :
    Function.Injective (Finsupp.weight (R := ℕ) (monomialExponent ε)) := by
  intro d d' h
  rw [weight_monomialExponent, weight_monomialExponent] at h
  have h' := congrFun (ε.injective h)
  ext i
  exact_mod_cast h' i

/-- A power of the monomial `t ^ a` with an integer exponent. -/
theorem hahnSingle_one_zpow (a : Γ') (n : ℤ) :
    (HahnSeries.single a (1 : k)) ^ n = HahnSeries.single (n • a) 1 := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · rw [zpow_natCast, HahnSeries.single_pow, one_pow, natCast_zsmul]
  · rw [zpow_neg, zpow_natCast, HahnSeries.single_pow, one_pow, neg_zsmul, natCast_zsmul]
    apply inv_eq_of_mul_eq_one_right
    rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one, HahnSeries.single_zero_one]

variable [Fintype σ] [DecidableEq σ]

variable (σ k) in
/-- **The Laurent monomials of `k(x)`.** The character `γ ↦ x ^ γ = ∏ i, x_i ^ (γ i)` of `ℤ ^ σ`. -/
noncomputable def rationalLaurentMonomial : AddChar (σ → ℤ) (FractionRing (MvPolynomial σ k)) where
  toFun γ := ∏ i, algebraMap (MvPolynomial σ k) (FractionRing (MvPolynomial σ k)) (MvPolynomial.X i) ^ γ i
  map_zero_eq_one' := by simp
  map_add_eq_mul' γ δ := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hX : algebraMap (MvPolynomial σ k) (FractionRing (MvPolynomial σ k)) (MvPolynomial.X i) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (MvPolynomial.X_ne_zero i)
    rw [Pi.add_apply, zpow_add₀ hX]

omit [IsOrderedAddMonoid Γ'] [DecidableEq σ] in
/-- The Laurent monomial `x ^ γ` is the product of the powers of the variables. -/
theorem rationalLaurentMonomial_apply (γ : σ → ℤ) :
    rationalLaurentMonomial σ k γ =
      ∏ i, algebraMap (MvPolynomial σ k) (FractionRing (MvPolynomial σ k)) (MvPolynomial.X i) ^ γ i :=
  rfl

/-- The Laurent monomial `x ^ γ` goes to `t ^ (ε γ)`. -/
theorem rationalHahn_rationalLaurentMonomial (ε : (σ → ℤ) ≃+ Γ') (γ : σ → ℤ) :
    rationalHahn (monomialExponent ε) (weight_monomialExponent_injective ε) (rationalLaurentMonomial σ k γ) =
      HahnSeries.single (ε γ) 1 := by
  rw [rationalLaurentMonomial_apply, map_prod]
  simp_rw [map_zpow₀, rationalHahn_X, hahnSingle_one_zpow]
  have hγ : ∑ i, γ i • (Pi.single i 1 : σ → ℤ) = γ := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  have hsum : ∑ i, γ i • monomialExponent ε i = ε γ := by
    conv_rhs => rw [← hγ]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => (map_zsmul ε (γ i) _).symm
  rw [prod_hahnSingle_one, hsum]

variable [Archimedean Γ']

variable (k) in
/-- The embedding of `B = k(x)` into `LF` with `x_i ↦ t ^ (ε e_i)` (A9.5 and A9.7 for `B`). -/
noncomputable def rationalHahnLF (ε : (σ → ℤ) ≃+ Γ') :
    FractionRing (MvPolynomial σ k) →+* locallyFiniteSubfield Γ' k :=
  (rationalHahn (monomialExponent ε) (weight_monomialExponent_injective ε)).codRestrict _
    (hahnLocallyFinite_rationalHahn _ _)

variable (k) in
/-- **The base field `K = B^h` of Target T1.** The henselization of `B = k(x)` in the algebraic closure `Ω` of `LF`, for the valuation ring `W` of `Ω`. -/
noncomputable abbrev t1Base (ε : (σ → ℤ) ≃+ Γ') : Subfield (HahnClosure Γ' k) :=
  hahnHenselization (rationalHahnLF k ε)

variable (k) in
/-- The inclusion of `B = k(x)` in `K = B^h`. -/
noncomputable def t1Of (ε : (σ → ℤ) ≃+ Γ') : FractionRing (MvPolynomial σ k) →+* t1Base k ε :=
  hahnHenselizationOf (rationalHahnLF k ε)

variable (k) in
/-- The coefficients `k → K`. -/
noncomputable def t1Coeff (ε : (σ → ℤ) ≃+ Γ') : k →+* t1Base k ε :=
  (t1Of k ε).comp ((algebraMap (MvPolynomial σ k) (FractionRing (MvPolynomial σ k))).comp
    MvPolynomial.C)

variable (k) in
/-- The Laurent monomials `x ^ γ` of `K`. -/
noncomputable def t1Monomial (ε : (σ → ℤ) ≃+ Γ') : AddChar (σ → ℤ) (t1Base k ε) :=
  (t1Of k ε : FractionRing (MvPolynomial σ k) →* t1Base k ε).compAddChar (rationalLaurentMonomial σ k)

variable (k) in
/-- **The valuation of `K = B^h`.** The value of `y` is `χ` of the order of its Hahn series. -/
noncomputable def t1Valuation (ε : (σ → ℤ) ≃+ Γ') (χ : AddChar Γ' Γ₀)
    (hχ : ∀ g g' : Γ', g ≤ g' ↔ χ g' ≤ χ g) : Valuation (t1Base k ε) Γ₀ :=
  hahnHenselizationValuation (rationalHahnLF k ε) χ hχ

variable (ε : (σ → ℤ) ≃+ Γ') (χ : AddChar Γ' Γ₀) (hχ : ∀ g g' : Γ', g ≤ g' ↔ χ g' ≤ χ g)

omit [Fintype σ] in
/-- The Hahn series of an element of `B` is its image under `rationalHahn`. -/
theorem hahnHenselizationEmbedding_t1Of (b : FractionRing (MvPolynomial σ k)) :
    hahnHenselizationEmbedding (rationalHahnLF k ε) (t1Of k ε b) =
      rationalHahn (monomialExponent ε) (weight_monomialExponent_injective ε) b :=
  hahnHenselizationEmbedding_of _ b

/-- **The monomials go to monomials.** The element `a x ^ γ` of `K` goes to `a t ^ (ε γ)`. -/
theorem hahnHenselizationEmbedding_t1_monomial (a : k) (γ : σ → ℤ) :
    hahnHenselizationEmbedding (rationalHahnLF k ε) (t1Coeff k ε a * t1Monomial k ε γ) =
      HahnSeries.single (ε γ) a := by
  rw [map_mul]
  have h1 : hahnHenselizationEmbedding (rationalHahnLF k ε) (t1Coeff k ε a) = HahnSeries.C a :=
    (hahnHenselizationEmbedding_t1Of ε _).trans (rationalHahn_C _ _ a)
  have h2 : hahnHenselizationEmbedding (rationalHahnLF k ε) (t1Monomial k ε γ) =
      HahnSeries.single (ε γ) 1 :=
    (hahnHenselizationEmbedding_t1Of ε _).trans (rationalHahn_rationalLaurentMonomial ε γ)
  rw [h1, h2, HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]

/-- The value of the monomial `x ^ γ` is `χ (ε γ)`. -/
theorem t1Valuation_t1Monomial (γ : σ → ℤ) : t1Valuation k ε χ hχ (t1Monomial k ε γ) = χ (ε γ) := by
  have h2 : hahnHenselizationEmbedding (rationalHahnLF k ε) (t1Monomial k ε γ) =
      HahnSeries.single (ε γ) 1 :=
    (hahnHenselizationEmbedding_t1Of ε _).trans (rationalHahn_rationalLaurentMonomial ε γ)
  show charValue χ (hahnHenselizationEmbedding (rationalHahnLF k ε) (t1Monomial k ε γ)) = _
  rw [h2, charValue_of_ne χ (HahnSeries.single_ne_zero one_ne_zero), HahnSeries.order_single one_ne_zero]

omit [Fintype σ] in
/-- **The valuation of `B` is the monomial valuation.** The value of `b ∈ B` is `χ` of the order of `rationalHahn b`, and this order is the monomial valuation of `b` (`Singularity.addVal_rationalHahn`). -/
theorem t1Valuation_t1Of (b : FractionRing (MvPolynomial σ k)) :
    t1Valuation k ε χ hχ (t1Of k ε b) =
      charValuation χ hχ (rationalHahn (monomialExponent ε) (weight_monomialExponent_injective ε) b) :=
  congrArg (charValuation χ hχ) (hahnHenselizationEmbedding_t1Of ε b)

/-- The value of an element is `χ` of the order of its Hahn series. -/
theorem t1Valuation_eq_hahnValue (y : t1Base k ε) :
    t1Valuation k ε χ hχ y = hahnValue (t1Valuation k ε χ hχ) (t1Monomial k ε) ε
      (hahnHenselizationEmbedding (rationalHahnLF k ε) y) := by
  rcases eq_or_ne (hahnHenselizationEmbedding (rationalHahnLF k ε) y) 0 with h | h
  · rw [h, hahnValue_zero]
    show charValue χ (hahnHenselizationEmbedding (rationalHahnLF k ε) y) = 0
    rw [h, charValue_zero]
  · rw [hahnValue_of_ne h, t1Valuation_t1Monomial, AddEquiv.apply_symm_apply]
    exact charValue_of_ne χ h

/-- The monomials have the order of their exponents. -/
theorem isValueOrder_t1 : IsValueOrder (t1Valuation k ε χ hχ) (t1Monomial k ε) ε := by
  intro η η'
  rw [t1Valuation_t1Monomial, t1Valuation_t1Monomial]
  exact hχ _ _

/-- **H1 holds for `K = B^h`.** Let the values of `χ` go below each positive value. Then the embedding of the henselization into `k((Γ'))` is a `Singularity.HahnBaseEmbedding` for the valuation `t1Valuation k ε χ hχ`. -/
noncomputable def t1HahnBaseEmbedding (hχc : ∀ r : Γ₀, 0 < r → ∃ g : Γ', χ g < r) :
    HahnBaseEmbedding (t1Valuation k ε χ hχ) (t1Coeff k ε) (t1Monomial k ε) ε :=
  HahnBaseEmbedding.ofLocallyFinite (isValueOrder_t1 ε χ hχ)
    (fun r hr => by
      obtain ⟨g, hg⟩ := hχc r hr
      exact ⟨ε.symm g, by rw [t1Valuation_t1Monomial, AddEquiv.apply_symm_apply]; exact hg⟩)
    (hahnHenselizationEmbedding (rationalHahnLF k ε)) (hahnHenselizationEmbedding_t1_monomial ε)
    (t1Valuation_eq_hahnValue ε χ hχ) (hahnLocallyFinite_hahnHenselizationEmbedding _)

omit [Fintype σ] in
/-- **The valuation ring of `K = B^h`** is `W ∩ K`. So `K` with `t1Valuation k ε χ hχ` is the henselization of `B` for the restriction of `W`. -/
theorem valuationSubring_t1Valuation :
    (t1Valuation k ε χ hχ).valuationSubring =
      (hahnClosureValuationSubring Γ' k).comap (t1Base k ε).subtype :=
  valuationSubring_hahnHenselizationValuation _ χ hχ

omit [Fintype σ] in
/-- The valuation ring of `K = B^h` is henselian. -/
theorem henselianLocalRing_t1Valuation :
    HenselianLocalRing (t1Valuation k ε χ hχ).valuationSubring :=
  henselianLocalRing_hahnHenselizationValuation _ χ hχ

omit [Fintype σ] in
/-- The coefficients have value `1`. -/
theorem t1Valuation_t1Coeff {a : k} (ha : a ≠ 0) : t1Valuation k ε χ hχ (t1Coeff k ε a) = 1 := by
  have h1 : hahnHenselizationEmbedding (rationalHahnLF k ε) (t1Coeff k ε a) = HahnSeries.C a :=
    (hahnHenselizationEmbedding_t1Of ε _).trans (rationalHahn_C _ _ a)
  show charValue χ (hahnHenselizationEmbedding (rationalHahnLF k ε) (t1Coeff k ε a)) = 1
  rw [h1, HahnSeries.C_apply, charValue_of_ne χ (HahnSeries.single_ne_zero ha),
    HahnSeries.order_single ha, AddChar.map_zero_eq_one]

/-- Each nonzero value is the value of a monomial. -/
theorem exists_t1Valuation_eq {y : t1Base k ε} (hy : y ≠ 0) :
    ∃ γ : σ → ℤ, t1Valuation k ε χ hχ y = t1Valuation k ε χ hχ (t1Monomial k ε γ) := by
  have h : hahnHenselizationEmbedding (rationalHahnLF k ε) y ≠ 0 :=
    (map_ne_zero_iff _ (hahnHenselizationEmbedding (rationalHahnLF k ε)).injective).2 hy
  refine ⟨ε.symm (hahnHenselizationEmbedding (rationalHahnLF k ε) y).order, ?_⟩
  rw [t1Valuation_eq_hahnValue, hahnValue_of_ne h]

/-- Distinct monomials have distinct values. -/
theorem t1Valuation_t1Monomial_injective {γ δ : σ → ℤ}
    (h : t1Valuation k ε χ hχ (t1Monomial k ε γ) = t1Valuation k ε χ hχ (t1Monomial k ε δ)) : γ = δ := by
  rw [t1Valuation_t1Monomial, t1Valuation_t1Monomial] at h
  exact ε.injective (le_antisymm ((hχ _ _).2 h.ge) ((hχ _ _).2 h.le))

omit [Fintype σ] in
/-- The field `K = B^h` has characteristic `p`. -/
theorem charP_t1Base (p : ℕ) [CharP k p] : CharP (t1Base k ε) p :=
  charP_of_injective_ringHom (t1Coeff k ε).injective p

/-- **The Hahn representative for `K = B^h`.** This is `Singularity.exists_hahnRepresentative` without the hypothesis `HahnBaseEmbedding`: some `K`-subalgebra `D` with `θ ∈ D` has a Hahn representative. -/
theorem exists_hahnRepresentative_t1Base {L : Type*} [Field L] [Algebra (t1Base k ε) L]
    (hχc : ∀ r : Γ₀, 0 < r → ∃ g : Γ', χ g < r) (p : ℕ) [Fact p.Prime] [CharP k p]
    {w : Valuation L Γ₀} (hL : ImmediateOver (t1Valuation k ε χ hχ) w) {θ : L}
    (hθ : ∀ a : t1Base k ε, θ ≠ algebraMap (t1Base k ε) L a)
    (hT : IsTranscendentalApproximationType (t1Valuation k ε χ hχ) w θ) :
    ∃ D : Subalgebra (t1Base k ε) L, θ ∈ D ∧
      Nonempty (HahnRepresentative (t1Valuation k ε χ hχ) w (t1Coeff k ε) (t1Monomial k ε) p D) :=
  exists_hahnRepresentative (t1HahnBaseEmbedding ε χ hχ hχc) p (isValueOrder_t1 ε χ hχ) hL hθ hT

/-- **The tie theorem for `K = B^h`.** This is `Singularity.tie_value_mem_pGroup_of_hahnBase` for the base field `K = Singularity.t1Base k ε` with the valuation `Singularity.t1Valuation k ε χ hχ`, without the hypothesis `HahnBaseEmbedding` (H1) and without the conditions on the coefficients and the monomials. H2 (`IsTranscendentalApproximationType`) and the other hypotheses stay. -/
theorem tie_value_mem_pGroup_of_t1Base {N L ιB : Type*} [Field N] [Field L] [Fintype ιB]
    [Algebra (t1Base k ε) N] [Algebra N L] [Algebra (t1Base k ε) L]
    [IsScalarTower (t1Base k ε) N L] {p : ℕ} [Fact p.Prime] [CharP k p] [PerfectRing k p]
    [CharP L p] [MulArchimedean Γ₀] [CharP N p] [IsAlgClosed k]
    (hχc : ∀ r : Γ₀, 0 < r → ∃ g : Γ', χ g < r) {w : Valuation L Γ₀} {wN : Valuation N Γ₀}
    [HenselianLocalRing wN.valuationSubring] {xB : ιB → t1Base k ε}
    (hB : GradedPBasis (t1Valuation k ε χ hχ) p xB) (hL : ImmediateOver (t1Valuation k ε χ hχ) w)
    (hNL : ∀ y : N, w (algebraMap N L y) = wN y) (f : N[X]) {d : ℕ}
    (hd : f.natDegree ≤ d) {Λ t : N} (hΛ : Λ ≠ 0) {μ : σ → ℤ} (ι : k →+* N)
    (hι : ∀ a : k, ι a = algebraMap (t1Base k ε) N (t1Coeff k ε a))
    (hres : ∀ y : N, wN y ≤ 1 → ∃ e : k, wN (y - ι e) < 1)
    (hdom : ∀ j ∈ Icc 1 d,
      wN (tieCoeff f Λ (algebraMap (t1Base k ε) N (t1Monomial k ε μ)) t j) ≤ 1)
    (hpow : ∀ j ∈ Icc 1 d,
      wN (tieCoeff f Λ (algebraMap (t1Base k ε) N (t1Monomial k ε μ)) t j) = 1 → ∃ i, j = p ^ i)
    (h1 : wN (tieCoeff f Λ (algebraMap (t1Base k ε) N (t1Monomial k ε μ)) t 1) = 1) {J : ℕ}
    (hJ1 : 1 < J) (hJd : J ≤ d)
    (hJ : wN (tieCoeff f Λ (algebraMap (t1Base k ε) N (t1Monomial k ε μ)) t J) = 1) {S : Set N}
    (happrox : ∀ η₀ : Γ₀, η₀ < 1 → ∃ a ∈ S, ∃ δ : Γ₀, (∀ j ∈ Icc 1 d,
      wN ((hasseDeriv j f).eval a - (hasseDeriv j f).eval t) ≤
        δ * wN ((hasseDeriv j f).eval t)) ∧
      max δ η₀ * max 1 (wN ((t - a) * Λ⁻¹)) ^ d < 1)
    (hS : ∀ a ∈ S, ∃ A : t1Base k ε, f.eval a = algebraMap (t1Base k ε) N A) {θ : L}
    (hT : IsTranscendentalApproximationType (t1Valuation k ε χ hχ) w θ)
    (hθ : θ ^ p - θ = algebraMap N L (f.eval t)) (hμ : 1 ≤ t1Valuation k ε χ hχ (t1Monomial k ε μ))
    (hdist_le : ∀ c : t1Base k ε, t1Valuation k ε χ hχ (t1Monomial k ε μ) ≤
      w (algebraMap N L (f.eval t) - algebraMap (t1Base k ε) L c))
    (hdist_ge : ∀ r : Γ₀, t1Valuation k ε χ hχ (t1Monomial k ε μ) < r →
      ∃ c : t1Base k ε, w (algebraMap N L (f.eval t) - algebraMap (t1Base k ε) L c) < r) :
    ∃ γ : σ → ℤ, wN ((hasseDeriv J f).eval t) = t1Valuation k ε χ hχ (t1Monomial k ε (p • γ)) := by
  have := charP_t1Base (k := k) ε p
  exact tie_value_mem_pGroup_of_hahnBase hB (t1HahnBaseEmbedding ε χ hχ hχc) (isValueOrder_t1 ε χ hχ)
    hL hNL (fun a ha => t1Valuation_t1Coeff ε χ hχ ha) (fun a ha => exists_t1Valuation_eq ε χ hχ ha)
    (fun γ δ h => t1Valuation_t1Monomial_injective ε χ hχ h) f hd hΛ ι hι hres hdom hpow h1 hJ1
    hJd hJ happrox hS hT hθ hμ hdist_le hdist_ge

end T1

end Singularity
