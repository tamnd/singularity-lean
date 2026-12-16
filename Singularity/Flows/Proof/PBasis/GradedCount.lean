/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Model.Defs
import Singularity.Flows.Proof.PBasis.Orthonormal

/-!
# A graded `p`-basis has at least `e'(v) + s'(v)` members

This file is the first half of Lemma CK, item F41 of the proof of Statement F (issue #1434). Let
`v` be a valuation of a function field `K` of characteristic `p` over an F-finite field `k`, and
let `t_0, ..., t_{s-1}` be a graded `p`-basis of `(K, v)` (`Singularity.Model.IsGradedPBasis`).
Then `s` is at least the Frobenius number `e'(v) = dim Γ_v / pΓ_v` plus the `p`-degree
`s'(v) = pdeg κ_v` of the residue field.

## Main results

* `Singularity.Model.IsGradedPBasis.pow_pDegree_le_card_filter`: for each `z ≠ 0`, at least
  `p^{s'(v)}` monomials `t^I`, `I ∈ {0, ..., p - 1}^s`, have the class of `v(z)` in `Γ_v / pΓ_v`.
* `Singularity.Model.IsGradedPBasis.frobeniusValueNumber_add_pDegree_le`:
  `e'(v) + s'(v) ≤ s`.

## Proof

Fix `z ≠ 0` and let `F` be the set of the exponents `I` with `[v(t^I)] = [v(z)]`. For `I ∈ F`
there is `c_I ≠ 0` with `v(t^I) = v(z) v(c_I)^p`, so `w_I = t^I / (z c_I^p)` is a unit of `v`.
The residues of the `w_I` span `κ_v` over `κ_v^p`. Indeed, let `ℓ` be a lift of a residue `y`.
The graded `p`-basis gives `a` with `|zℓ - ∑_I t^I a_I^p| < |zℓ|`, and every term has value at
most `|zℓ| ≤ |z|`. The terms with `I ∉ F` have a value of another class, so a value below `|z|`.
For `I ∈ F` the element `b_I = c_I a_I` has value at most `1`, and
`|ℓ - ∑_{I ∈ F} b_I^p w_I| < 1`. So `y` is the sum of the `res(b_I)^p res(w_I)`. Since
`[κ_v : κ_v^p] = p^{s'(v)}`, `F` has at least `p^{s'(v)}` members.

Every class of `Γ_v / pΓ_v` is the class of some `v(z)`, and `Γ_v / pΓ_v` has `p^{e'(v)}`
classes. Counting the `p^s` monomials by class gives `p^{e'(v)} p^{s'(v)} ≤ p^s`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal IsLocalRing Module Singularity.Algebra

universe u

namespace Singularity

namespace Model

namespace IsGradedPBasis

section Fibre

variable {K : Type*} [Field K] {v : Valuation K ℝ≥0} {p : ℕ} {n s : ℕ} {t : Fin n → K}

open Classical in
/-- **The monomials of one class.** For a graded `p`-basis `t_0, ..., t_{s-1}` and `z ≠ 0`, at
least `p^{s'(v)}` of the monomials `t^I`, `I ∈ {0, ..., p - 1}^s`, have the class of `v(z)` in
`Γ_v / pΓ_v`, where `s'(v)` is the `p`-degree of the residue field. -/
theorem pow_pDegree_le_card_filter [hp : Fact p.Prime] [CharP (ResidueField v.valuationSubring) p]
    (h : IsGradedPBasis p v t s) (hκ : IsFFiniteField (ResidueField v.valuationSubring) p)
    {z : K} (hz : z ≠ 0) :
    p ^ (pDegree (ResidueField v.valuationSubring) p).toNat ≤
      (Finset.univ.filter fun I : BaseIndex n s → Fin p =>
        valueClass v.valuationSubring p (∏ m : BaseIndex n s, t m.1 ^ (I m : ℕ)) =
          valueClass v.valuationSubring p z).card := by
  classical
  set V := v.valuationSubring
  obtain ⟨M, hM⟩ : ∃ M : (BaseIndex n s → Fin p) → K,
      ∀ I, M I = ∏ m : BaseIndex n s, t m.1 ^ (I m : ℕ) := ⟨_, fun _ => rfl⟩
  simp only [← hM]
  set F := Finset.univ.filter fun I => valueClass V p (M I) = valueClass V p z
  have hM0 : ∀ I, M I ≠ 0 := fun I => by
    rw [hM]
    exact Finset.prod_ne_zero_iff.2 fun m _ => pow_ne_zero _ (h.ne_zero m)
  have hvz : 0 < v z := (Valuation.pos_iff v).2 hz
  have hc : ∀ I ∈ F, ∃ c : K, c ≠ 0 ∧ v (M I) = v z * v c ^ p := fun I hI =>
    exists_valuation_eq_mul_pow_of_valueClass_eq (hM0 I) hz (Finset.mem_filter.1 hI).2
  choose! c hc0 hcv using hc
  let w : F → K := fun I => (z * c I ^ p)⁻¹ * M I
  have hw : ∀ I : F, v (w I) = 1 := fun I => by
    rw [map_mul, map_inv₀, map_mul, map_pow, ← hcv I I.2,
      inv_mul_cancel₀ ((Valuation.ne_zero_iff v).2 (hM0 I))]
  let u : F → V := fun I => ⟨w I, (v.mem_valuationSubring_iff _).2 (hw I).le⟩
  -- The residues of the `w_I` span `κ_v` over `κ_v^p`.
  have hspan : Submodule.span (frobenius (ResidueField V) p).fieldRange
      (Set.range fun I : F => residue V (u I)) = ⊤ := by
    refine eq_top_iff.2 fun y _ => ?_
    obtain ⟨ℓ, rfl⟩ := residue_surjective y
    by_cases hℓ0 : (ℓ : K) = 0
    · rw [show ℓ = 0 from Subtype.ext hℓ0, map_zero]
      exact zero_mem _
    have hvℓ : v (ℓ : K) ≤ 1 := (v.mem_valuationSubring_iff _).1 ℓ.2
    obtain ⟨a, ha⟩ := h.exists_valuation_sub_lt (mul_ne_zero hz hℓ0)
    simp only [← hM] at ha
    have hgz : v (z * ℓ) ≤ v z := by
      rw [map_mul]
      exact mul_le_of_le_one_right' hvℓ
    have hsum : v (∑ I, M I * a I ^ p) = v (z * ℓ) := by
      have := v.map_sub_eq_of_lt_left ha
      rwa [sub_sub_cancel] at this
    have hle : ∀ J, v (M J * a J ^ p) ≤ v z := fun J => by
      have := h.valuation_le a J
      simp only [← hM] at this
      exact (this.trans_eq hsum).trans hgz
    -- The terms off the class of `v(z)` have value below `|z|`.
    have hoff : ∀ J ∉ F, v (M J * a J ^ p) < v z := fun J hJ => by
      refine lt_of_le_of_ne (hle J) fun heq => hJ (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
      have ha0 : a J ≠ 0 := fun h0 => by
        rw [h0, zero_pow hp.out.ne_zero, mul_zero, map_zero] at heq
        exact hvz.ne heq
      rw [← valueClass_eq_of_valuation_eq heq, valueClass_mul (hM0 J) (pow_ne_zero _ ha0),
        valueClass_pow_self, add_zero]
    -- On the class of `v(z)`, the elements `b_I = c_I a_I` have value at most `1`.
    have hb : ∀ I : F, v (c I * a I) ≤ 1 := fun I => by
      have h1 := hle I
      rw [map_mul, map_pow, hcv I I.2, mul_assoc, ← mul_pow, ← map_mul] at h1
      have h2 : v (c I * a I) ^ p ≤ 1 := le_of_mul_le_mul_left (h1.trans_eq (mul_one _).symm) hvz
      exact (pow_le_one_iff_of_nonneg zero_le hp.out.ne_zero).1 h2
    let b : F → V := fun I => ⟨c I * a I, (v.mem_valuationSubring_iff _).2 (hb I)⟩
    have hres : residue V ℓ = ∑ I : F, residue V (b I) ^ p * residue V (u I) := by
      have h0 : residue V (ℓ - ∑ I : F, b I ^ p * u I) = 0 := by
        refine (residue_eq_zero_iff _).2 (v.mem_maximalIdeal_iff.2 ?_)
        push_cast [b, u, w]
        -- `z (ℓ - ∑_{I ∈ F} b_I^p w_I)` is the error of the approximation plus the terms off `F`.
        have hzS : z * ∑ I : F, (c I * a I) ^ p * ((z * c I ^ p)⁻¹ * M I) =
            ∑ I ∈ F, M I * a I ^ p := by
          rw [Finset.mul_sum, ← Finset.sum_coe_sort F]
          refine Finset.sum_congr rfl fun I _ => ?_
          have hzc : z * c I ^ p ≠ 0 := mul_ne_zero hz (pow_ne_zero _ (hc0 I I.2))
          calc z * ((c I * a I) ^ p * ((z * c I ^ p)⁻¹ * M I))
              = (z * c I ^ p) * (z * c I ^ p)⁻¹ * (M I * a I ^ p) := by ring
            _ = M I * a I ^ p := by rw [mul_inv_cancel₀ hzc, one_mul]
        have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ F)
          (fun I => M I * a I ^ p)
        have hF : Finset.univ.filter (· ∈ F) = F := by
          ext I
          simp
        rw [hF] at hsplit
        have hid : z * ((ℓ : K) - ∑ I : F, (c I * a I) ^ p * ((z * c I ^ p)⁻¹ * M I)) =
            (z * ℓ - ∑ I, M I * a I ^ p) +
              ∑ J ∈ Finset.univ.filter (· ∉ F), M J * a J ^ p := by
          linear_combination -hzS - hsplit
        have hlt : v (z * ((ℓ : K) - ∑ I : F, (c I * a I) ^ p * ((z * c I ^ p)⁻¹ * M I))) <
            v z * 1 := by
          rw [hid, mul_one]
          refine v.map_add_lt (ha.trans_le hgz) (v.map_sum_lt hvz.ne' fun J hJ => ?_)
          exact hoff J (Finset.mem_filter.1 hJ).2
        rw [map_mul] at hlt
        exact lt_of_mul_lt_mul_left hlt zero_le
      rw [map_sub, map_sum, sub_eq_zero] at h0
      simpa only [map_mul, map_pow] using h0
    rw [hres]
    refine Submodule.sum_mem _ fun I _ => ?_
    have hfr : residue V (b I) ^ p ∈ (frobenius (ResidueField V) p).fieldRange := by
      rw [← frobenius_def]
      exact RingHom.mem_fieldRange_self _ _
    exact Submodule.smul_mem _ (⟨_, hfr⟩ : ↥(frobenius (ResidueField V) p).fieldRange)
      (Submodule.subset_span (Set.mem_range_self I))
  have : FiniteDimensional (frobenius (ResidueField V) p).fieldRange (ResidueField V) :=
    Module.finite_of_finrank_pos (by
      rw [finrank_frobenius_fieldRange_eq_pow hκ]
      exact pow_pos hp.out.pos _)
  have hle := finrank_range_le_card (R := (frobenius (ResidueField V) p).fieldRange)
    (fun I : F => residue V (u I))
  rwa [Set.finrank, hspan, finrank_top, finrank_frobenius_fieldRange_eq_pow hκ,
    Fintype.card_coe] at hle

end Fibre

section Count

variable {p : ℕ} [hp : Fact p.Prime] {k K : Type u} [Field k] [Field K] [Algebra k K] [CharP k p]

/-- **Lemma CK, the count.** Let `k` be F-finite, `K / k` a function field and `v` a valuation of
`K` trivial on `k`. If `t_0, ..., t_{s-1}` is a graded `p`-basis of `(K, v)`, then
`e'(v) + s'(v) ≤ s`, where `e'(v) = dim Γ_v / pΓ_v` and `s'(v) = pdeg κ_v`. -/
theorem frobeniusValueNumber_add_pDegree_le (hk : IsFFiniteField k p) (hK : IsFunctionField k K)
    {v : Valuation K ℝ≥0} [Algebra k v.valuationSubring] [IsScalarTower k v.valuationSubring K]
    {n s : ℕ} {t : Fin n → K} (h : IsGradedPBasis p v t s) :
    frobeniusValueNumber p v.valuationSubring +
      (pDegree (IsLocalRing.ResidueField v.valuationSubring) p).toNat ≤ s := by
  classical
  have : CharP (ResidueField v.valuationSubring) p := (Algebra.charP_iff k _ p).mp inferInstance
  have : Algebra.EssFiniteType k K := IntermediateField.fg_top_iff.mp hK
  have : NeZero p := ⟨hp.out.ne_zero⟩
  obtain ⟨hr, hs⟩ := Cardinal.add_lt_aleph0_iff.mp
    ((abhyankar_inequality (k := k) v.valuationSubring).trans_lt (trdeg_lt_aleph0 k K))
  rw [(TensorProduct.isBaseChange ℤ (Additive v.valuationSubring.ValueGroupˣ) ℚ).rank_eq] at hr
  have : Module.Finite (ZMod p) (ModN (Additive v.valuationSubring.ValueGroupˣ) p) :=
    finite_modN_of_rank_lt_aleph0 (p := p) hr
  have hκ : IsFFiniteField (ResidueField v.valuationSubring) p := pDegree_lt_top_iff.1
    ((pDegree_le_trdeg_add hk hs).trans_lt
      (ENat.add_lt_top.2 ⟨ENat.natCast_lt_top _, pDegree_lt_top_iff.mpr hk⟩))
  have : Finite (ModN (Additive v.valuationSubring.ValueGroupˣ) p) :=
    Module.finite_of_finite (ZMod p)
  let := Fintype.ofFinite (ModN (Additive v.valuationSubring.ValueGroupˣ) p)
  have hcard : Fintype.card (ModN (Additive v.valuationSubring.ValueGroupˣ) p) =
      p ^ frobeniusValueNumber p v.valuationSubring := by
    rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
    rfl
  -- Counting the monomials by class.
  have hcount : p ^ frobeniusValueNumber p v.valuationSubring *
      p ^ (pDegree (ResidueField v.valuationSubring) p).toNat ≤
        p ^ Fintype.card (BaseIndex n s) := by
    rw [← hcard, ← smul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    have h1 := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (BaseIndex n s → Fin p))) (t := Finset.univ)
      (f := fun I => valueClass v.valuationSubring p (∏ m : BaseIndex n s, t m.1 ^ (I m : ℕ)))
      fun _ _ => Finset.mem_univ _
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at h1
    rw [h1]
    refine Finset.sum_le_sum fun C _ => ?_
    obtain ⟨z, hz, rfl⟩ := exists_valueClass_eq (v := v) (p := p) C
    exact h.pow_pDegree_le_card_filter hκ hz
  have hB : Fintype.card (BaseIndex n s) ≤ s :=
    (Fintype.card_le_of_injective (fun m : BaseIndex n s => (⟨m.1, m.2⟩ : Fin s)) fun m m' hm =>
      Subtype.ext (Fin.ext (Fin.mk.inj_iff.1 hm))).trans_eq (Fintype.card_fin s)
  rw [← pow_add] at hcount
  exact ((Nat.pow_le_pow_iff_right hp.out.one_lt).1 hcount).trans hB

end Count

end IsGradedPBasis

end Model

end Singularity
