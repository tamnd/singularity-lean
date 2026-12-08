/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.MainTheorem.MonomialChart
import Singularity.MainTheorem.SmallDimTwo
import Singularity.Valuation.Abhyankar.Basic

/-!
# Statement M in dimension two, in the form of the book

This file proves Steps 4 to 6 of the proof of Proposition 22.3.2 of Volume 10. They turn the weak form of Statement M, with monomials in a whole regular system of parameters, into the form of Section 8.3, with monomials in `rr(V)` members of a regular system of parameters, when `trdeg_k K ≤ 2`. Together with Steps 1 to 3 (`rankOneMonomializationOver_two`) this gives Proposition 22.3.2, and together with Proposition 22.3.1 (`rankOneMonomializationOver_one`) Statement `M_1(k)` in the form of the book.

## Main results

* `rank_valueGroup_le_one`: if every non-zero value is an integer power of one value, then `rr(V) ≤ 1`.
* `exists_pow_eq_pow_of_rank_le_one`: if `rr(V) ≤ 1` and `v(x)`, `v(y)` lie in `(0, 1)`, then `v(x)^b = v(y)^a` for some positive integers `a`, `b`.
* `exists_monomial_of_valuation_pow_eq`: Steps 5 and 6, the Euclidean algorithm by monomial blowups.
* `RankOneMonomializationOver.ratRank`: Step 4. In transcendence degree at most two, the weak form of Statement M gives the form of the book.
* `rankOneMonomializationRatRankOver_two`: Proposition 22.3.2, Statement `M_2(k)` in the form of the book.
* `rankOneMonomializationRatRankOver_one`: Proposition 22.3.1, Statement `M_1(k)` in the form of the book.

## The proof

Let `R` be the local ring of `B` at the center of `V`, regular with regular system of parameters `s`, given by the weak form. Its dimension `d` is at least one, as `V` is not `K`, and at most `trdeg_k K ≤ 2`, by the dimension formula. If `d = 1`, then `R` is a discrete valuation ring, every value is a power of the value of a uniformizer, and `rr(V) = 1 = d`. If `d = 2`, then `rr(V) ≤ 2` by the inequality of Abhyankar. If `rr(V) = 2 = d` there is nothing to do. If `rr(V) = 1` and `s = {z₁, z₂}`, then `v(z₁)^b = v(z₂)^a` with positive integers `a` and `b`, and the Euclidean algorithm of Steps 5 and 6 (`chart_of_valuation_lt_one`, `chart_exists_isRegularSystemOfParameters`) runs by induction on `a + b`.

The book takes `a` and `b` coprime, so that the algorithm ends with `a = b = 1`. The proof here does not: it ends with `a = b`, where `v(z₁) = v(z₂)` as well.
-/

open IsLocalRing TensorProduct

universe u

namespace Singularity

section RationalRank

variable {K : Type u} [Field K] {V : ValuationSubring K}

/-- If every non-zero element of `K` has as value an integer power of `v(ϖ)`, then the rational rank of `V` is at most one. -/
theorem rank_valueGroup_le_one {ϖ : K} (hϖ : V.valuation ϖ ≠ 0)
    (h : ∀ x : K, x ≠ 0 → ∃ n : ℤ, V.valuation x = V.valuation ϖ ^ n) :
    Module.rank ℚ (ℚ ⊗[ℤ] Additive V.ValueGroupˣ) ≤ 1 := by
  rw [(TensorProduct.isBaseChange ℤ _ ℚ).rank_eq]
  have hspan : Submodule.span ℤ {Additive.ofMul (Units.mk0 _ hϖ)} = ⊤ := by
    refine eq_top_iff.2 fun γ _ => Submodule.mem_span_singleton.2 ?_
    obtain ⟨x, hx⟩ := V.valuation_surjective (γ.toMul : V.ValueGroup)
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact γ.toMul.ne_zero (by rw [← hx, map_zero])
    obtain ⟨n, hn⟩ := h x hx0
    refine ⟨n, Additive.toMul.injective (Units.ext ?_)⟩
    rw [toMul_zsmul, Units.val_zpow_eq_zpow_val, toMul_ofMul, Units.val_mk0, ← hn, hx]
  have := rank_span_le (R := ℤ) {Additive.ofMul (Units.mk0 _ hϖ)}
  rwa [hspan, rank_top, Cardinal.mk_singleton] at this

/-- In a linearly ordered group, two elements less than `1` that are linearly dependent over `ℤ` in the additive notation satisfy `g^b = h^a` for some positive integers `a` and `b`. -/
theorem exists_pow_eq_pow_of_not_linearIndependent {G : Type*} [CommGroup G] [LinearOrder G]
    [IsOrderedMonoid G] {g h : G} (hg : g < 1) (hh : h < 1)
    (hgh : ¬ LinearIndependent ℤ ![Additive.ofMul g, Additive.ofMul h]) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ g ^ b = h ^ a := by
  have pow_eq_one : ∀ {x : G}, x < 1 → ∀ {m : ℕ}, x ^ m = 1 → m = 0 := fun hx m e =>
    by_contra fun hm => (pow_lt_one' hx hm).ne e
  have key : ∀ m n : ℕ, g ^ m * h ^ n = 1 → m = 0 ∧ n = 0 := fun m n e => by
    obtain rfl : m = 0 := by_contra fun hm =>
      (mul_lt_one_of_lt_of_le (pow_lt_one' hg hm) (pow_le_one' hh.le n)).ne e
    exact ⟨rfl, pow_eq_one hh (by rwa [pow_zero, one_mul] at e)⟩
  have finish : ∀ m n : ℕ, g ^ m = h ^ n → (m = 0 → n ≠ 0) →
      ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ g ^ b = h ^ a := fun m n e hmn => by
    have h1 : m = 0 ↔ n = 0 := ⟨fun hm => pow_eq_one hh (by rw [← e, hm, pow_zero]),
      fun hn => pow_eq_one hg (by rw [e, hn, pow_zero])⟩
    exact ⟨n, m, Nat.pos_of_ne_zero fun hn => hmn (h1.2 hn) hn,
      Nat.pos_of_ne_zero fun hm => hmn hm (h1.1 hm), e⟩
  rw [LinearIndependent.pair_iff] at hgh
  push Not at hgh
  obtain ⟨s, t, hst, hne⟩ := hgh
  have e : g ^ s * h ^ t = 1 := congrArg Additive.toMul hst
  obtain ⟨m, rfl | rfl⟩ := s.eq_nat_or_neg <;> obtain ⟨n, rfl | rfl⟩ := t.eq_nat_or_neg
  · rw [zpow_natCast, zpow_natCast] at e
    obtain ⟨rfl, rfl⟩ := key m n e
    simp at hne
  · rw [zpow_neg, zpow_natCast, zpow_natCast, mul_inv_eq_one] at e
    exact finish m n e (by simpa using hne)
  · rw [zpow_neg, zpow_natCast, zpow_natCast, inv_mul_eq_one] at e
    exact finish m n e (by simpa using hne)
  · rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, ← mul_inv, inv_eq_one] at e
    obtain ⟨rfl, rfl⟩ := key m n e
    simp at hne

/-- If the rational rank of `V` is at most one, and `v(x)` and `v(y)` lie in `(0, 1)`, then `v(x)^b = v(y)^a` for some positive integers `a` and `b`. -/
theorem exists_pow_eq_pow_of_rank_le_one
    (hr : Module.rank ℚ (ℚ ⊗[ℤ] Additive V.ValueGroupˣ) ≤ 1) {x y : K}
    (hx0 : V.valuation x ≠ 0) (hx : V.valuation x < 1) (hy0 : V.valuation y ≠ 0)
    (hy : V.valuation y < 1) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ V.valuation x ^ b = V.valuation y ^ a := by
  rw [(TensorProduct.isBaseChange ℤ _ ℚ).rank_eq] at hr
  obtain ⟨a, b, ha, hb, e⟩ := exists_pow_eq_pow_of_not_linearIndependent
    ((Units.val_lt_val (a := Units.mk0 _ hx0) (b := 1)).1 hx)
    ((Units.val_lt_val (a := Units.mk0 _ hy0) (b := 1)).1 hy) fun hli => by
      have := (hli.cardinal_lift_le_rank.trans_eq (Cardinal.lift_uzero _)).trans hr
      rw [Cardinal.mk_fintype, Fintype.card_fin, Cardinal.lift_natCast, Nat.cast_le_one] at this
      omega
  exact ⟨a, b, ha, hb, by simpa using congrArg Units.val e⟩

end RationalRank

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {V : ValuationSubring K}

/-- The coercion to `K` of an integer power of a unit of the local ring at the center. -/
theorem coe_zpow_units {B : Subalgebra k K} [IsFractionRing B K] {hBV : ∀ b : B, (b : K) ∈ V}
    (w : (centerRing V hBV)ˣ) (n : ℤ) :
    (((w ^ n : (centerRing V hBV)ˣ) : centerRing V hBV) : K) =
      ((w : centerRing V hBV) : K) ^ n :=
  (congrArg Units.val
    (map_zpow (Units.map (algebraMap (centerRing V hBV) K).toMonoidHom) w n)).trans
      (Units.val_zpow_eq_zpow_val _ _)

/-- A unit of the local ring of `B` at the center of `V` is a unit of the local ring of a larger model `B'`. -/
theorem exists_units_coe_eq_of_le {B B' : Subalgebra k K} [IsFractionRing B K]
    [IsFractionRing B' K] {hBV : ∀ b : B, (b : K) ∈ V} {hB'V : ∀ b : B', (b : K) ∈ V}
    (hBB' : B ≤ B') (u : (centerRing V hBV)ˣ) :
    ∃ u' : (centerRing V hB'V)ˣ, ((u' : centerRing V hB'V) : K) = ((u : centerRing V hBV) : K) := by
  have hu : IsUnit (⟨_, mem_centerRing_of_le hBB' (u : centerRing V hBV).2⟩ : centerRing V hB'V) :=
    (isUnit_centerRing_iff _).2 ((isUnit_centerRing_iff (u : centerRing V hBV)).1 u.isUnit)
  exact ⟨hu.unit, rfl⟩

/-- **Steps 5 and 6 of the proof of Proposition 22.3.2.** Let `trdeg_k K ≤ 2`, and let `B ⊆ V` be an affine model whose local ring `R` at the center of `V` has dimension `2` and maximal ideal `(z₁, z₂)`, with `z₁, z₂ ≠ 0` and `v(z₁)^b = v(z₂)^a` for positive integers `a`, `b` with `a + b ≤ N`. Let every `ψ ∈ Ψ` be a unit of `R` times a Laurent monomial in `z₁` and `z₂`. Then there is an affine model `B' ⊇ B` in `V` whose local ring `R'` at the center of `V` has a regular system of parameters `s` with a member `z` such that every `ψ ∈ Ψ` is a unit of `R'` times an integer power of `z`.

The proof is the Euclidean algorithm on `(a, b)`. Let `b ≤ a` and `w = z₁ / z₂`. If `b < a`, then `v(w) < 1`, and the local ring of `B[w]` has dimension `2` and maximal ideal `(w, z₂)`, with `v(w)^b = v(z₂)^(a - b)` (Step 5). If `a = b`, then `v(w) = 1`, and `z₂` is a member of a regular system of parameters of the local ring of `B[w]`, in which `w` is a unit (Step 6). -/
theorem exists_monomial_of_valuation_pow_eq (htr : Algebra.trdeg k K ≤ 2) (Ψ : Finset K)
    (N : ℕ) :
    ∀ (B : Subalgebra k K) [IsFractionRing B K] (hBV : ∀ b : B, (b : K) ∈ V), IsAffineModel B →
      ringKrullDim (centerRing V hBV) = 2 → ∀ (z₁ z₂ : centerRing V hBV) (a b : ℕ),
      maximalIdeal (centerRing V hBV) = Ideal.span {z₁, z₂} → (z₁ : K) ≠ 0 → (z₂ : K) ≠ 0 →
      0 < a → 0 < b → a + b ≤ N → V.valuation (z₁ : K) ^ b = V.valuation (z₂ : K) ^ a →
      (∀ ψ ∈ Ψ, ∃ (u : (centerRing V hBV)ˣ) (c₁ c₂ : ℤ),
        ψ = ((u : centerRing V hBV) : K) * (z₁ : K) ^ c₁ * (z₂ : K) ^ c₂) →
      ∃ (B' : Subalgebra k K) (_ : IsFractionRing B' K) (hB'V : ∀ b : B', (b : K) ∈ V),
        B ≤ B' ∧ IsAffineModel B' ∧ ∃ (s : Finset (centerRing V hB'V)) (z : centerRing V hB'V),
          IsRegularSystemOfParameters s ∧ z ∈ s ∧ ∀ ψ ∈ Ψ, ∃ (u : (centerRing V hB'V)ˣ) (c : ℤ),
            ψ = ((u : centerRing V hB'V) : K) * (z : K) ^ c := by
  induction N with
  | zero =>
    intro B _ hBV _ _ z₁ z₂ a b _ _ _ ha _ hN
    omega
  | succ N ih =>
  intro B _ hBV hB hdim z₁ z₂ a b hm hz₁ hz₂ ha hb hN he hψ
  wlog hab : b ≤ a generalizing z₁ z₂ a b
  · refine this z₂ z₁ b a (by rw [hm, Set.pair_comm]) hz₂ hz₁ hb ha (by omega) he.symm
      (fun ψ hψΨ => ?_) (by omega)
    obtain ⟨u, c₁, c₂, rfl⟩ := hψ ψ hψΨ
    exact ⟨u, c₂, c₁, mul_right_comm _ _ _⟩
  have hv₂ : V.valuation (z₂ : K) < 1 := (mem_maximalIdeal_centerRing_iff z₂).1
    (hm ▸ Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  obtain ⟨w, hz⟩ : ∃ w : K, (z₁ : K) = w * z₂ := ⟨_, (div_mul_cancel₀ _ hz₂).symm⟩
  have hwb : V.valuation w ^ b = V.valuation (z₂ : K) ^ (a - b) := by
    refine mul_right_cancel₀ (pow_ne_zero b ((Valuation.ne_zero_iff V.valuation).2 hz₂)) ?_
    rw [← mul_pow, ← map_mul, ← hz, he, ← pow_add, Nat.sub_add_cancel hab]
  have hwV : w ∈ V := by
    rw [← V.valuation_le_one_iff]
    by_contra h
    exact (one_lt_pow' (not_le.1 h) hb.ne').not_ge (by rw [hwb]; exact pow_le_one' hv₂.le _)
  have hB' := isAffineModel_chartModel hB w
  have := hB'.2
  have hB'V : ∀ b : chartModel B w, (b : K) ∈ V := chartModel_le hBV hwV
  have hψ' : ∀ ψ ∈ Ψ, ∃ (u : (centerRing V hB'V)ˣ) (c₁ c₂ : ℤ),
      ψ = ((u : centerRing V hB'V) : K) * w ^ c₁ * (z₂ : K) ^ c₂ := fun ψ hψΨ => by
    obtain ⟨u, c₁, c₂, rfl⟩ := hψ ψ hψΨ
    obtain ⟨u', hu'⟩ := exists_units_coe_eq_of_le (hB'V := hB'V) (le_chartModel B w) u
    refine ⟨u', c₁, c₁ + c₂, ?_⟩
    rw [hu', hz, mul_zpow, zpow_add₀ hz₂]
    simp only [mul_assoc]
  rcases hab.lt_or_eq with hlt | heq
  · -- Step 5: `v(w) < 1`, and the algorithm continues with `(w, z₂)` and `(a - b, b)`.
    have hw1 : V.valuation w < 1 := ((V.valuation_le_one_iff w).2 hwV).lt_of_ne fun h => by
      rw [h, one_pow] at hwb
      exact (pow_lt_one' hv₂ (Nat.sub_pos_of_lt hlt).ne').ne' hwb
    obtain ⟨hm', hdim'⟩ := chart_of_valuation_lt_one (hB'V := hB'V) hB htr hm hdim hz hw1
    have hw0 : w ≠ 0 := by
      rintro rfl
      exact hz₁ (by rw [hz, zero_mul])
    obtain ⟨B'', _, hB''V, hle, hB'', s, z, hs, hzs, hψ''⟩ := ih (chartModel B w) hB'V hB' hdim'
      ⟨w, mem_centerRing_chartModel⟩ ⟨z₂, mem_centerRing_of_le (le_chartModel B w) z₂.2⟩
      (a - b) b hm' hw0 hz₂ (by omega) hb (by omega) hwb hψ'
    exact ⟨B'', ‹_›, hB''V, (le_chartModel B w).trans hle, hB'', s, z, hs, hzs, hψ''⟩
  · -- Step 6: `v(w) = 1`, so `w` is a unit, and `z₂` is a member of a regular system of
    -- parameters.
    rw [heq, Nat.sub_self, pow_zero] at hwb
    have hw1 : V.valuation w = 1 := ((V.valuation_le_one_iff w).2 hwV).eq_of_not_lt fun h =>
      (pow_lt_one' h ha.ne').ne hwb
    obtain ⟨s, hs, hzs⟩ :=
      chart_exists_isRegularSystemOfParameters (hB'V := hB'V) hB htr hm hdim hz hz₂
    obtain ⟨W, hW⟩ : ∃ W : (centerRing V hB'V)ˣ, ((W : centerRing V hB'V) : K) = w :=
      ⟨((isUnit_centerRing_iff ⟨w, mem_centerRing_chartModel⟩).2 hw1).unit, rfl⟩
    refine ⟨chartModel B w, ‹_›, hB'V, le_chartModel B w, hB', s, _, hs, hzs, fun ψ hψΨ => ?_⟩
    obtain ⟨u, c₁, c₂, rfl⟩ := hψ' ψ hψΨ
    refine ⟨u * W ^ c₁, c₂, ?_⟩
    rw [Units.val_mul, MulMemClass.coe_mul, coe_zpow_units, hW, Subtype.coe_mk]

/-- **Step 4 of the proof of Proposition 22.3.2.** In transcendence degree at most two, the weak form of Statement M, with monomials in a whole regular system of parameters, gives the form of the book, with monomials in `rr(V)` members of a regular system of parameters.

Let `R` be the local ring given by the weak form, with regular system of parameters `s` of `d` members. Then `1 ≤ d ≤ 2`. If `d = 1`, then `R` is a discrete valuation ring and `rr(V) = 1`. If `d = 2`, then `rr(V) ≤ 2` by the inequality of Abhyankar; if `rr(V) = 2` there is nothing to do, and if `rr(V) = 1` the Euclidean algorithm `exists_monomial_of_valuation_pow_eq` applies. -/
theorem RankOneMonomializationOver.ratRank {n : ℕ} (h : RankOneMonomializationOver k n)
    (hn : n ≤ 2) : RankOneMonomializationRatRankOver k n := by
  classical
  intro K _ _ hKf htr V hV hkV A hA hAV Ψ hΨ
  obtain ⟨B, R, hAB, hB, hBV, hR, hreg, s, hs, hψ⟩ := h K hKf htr V hV hkV A hA hAV Ψ hΨ
  have := hB.2
  have : Algebra.FiniteType k B := (Subalgebra.fg_iff_finiteType B).1 hB.1
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  have hBV' : ∀ b : B, (b : K) ∈ V := fun b => hBV b b.2
  obtain rfl : R = (centerRing V hBV').toSubring :=
    SetLike.coe_injective (hR.trans (coe_centerRing V hBV').symm)
  have htr2 : Algebra.trdeg k K ≤ 2 := htr.trans (by exact_mod_cast hn)
  have hs' : IsRegularSystemOfParameters (R := centerRing V hBV') s := hs
  have hmem : ∀ x ∈ s, (x : K) ≠ 0 ∧ V.valuation (x : K) < 1 := fun x hx =>
    ⟨fun h0 => hs'.notMem_sq hx (by rw [show x = 0 from Subtype.ext h0]; exact zero_mem _),
      (mem_maximalIdeal_centerRing_iff x).1 (hs'.mem_maximalIdeal hx)⟩
  have hne : ∀ x ∈ s, V.valuation (x : K) ≠ 0 := fun x hx =>
    (Valuation.ne_zero_iff _).2 (hmem x hx).1
  have hrr : ∀ x ∈ s, Module.rank ℚ (ℚ ⊗[ℤ] Additive V.ValueGroupˣ) ≠ 0 := fun x hx =>
    rank_valueGroup_ne_zero_of_valuation (hne x hx) (hmem x hx).2.ne
  obtain ⟨d, t, hd, -, hK⟩ :=
    Algebra.exists_ringKrullDim_eq_and_trdeg_eq_add k K (R := centerRing V hBV')
  have hsd : s.card = d := by exact_mod_cast hs'.2.trans hd
  have hd2 : d ≤ 2 := by
    have : ((d + t : ℕ) : Cardinal) ≤ 2 := hK ▸ htr2
    norm_cast at this
    omega
  rcases (by omega : s.card = 0 ∨ s.card = 1 ∨ s.card = 2) with h0 | h1 | h2
  · -- `d = 0` is impossible, as the center of `V` on `B` is not zero.
    obtain ⟨b, hb, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (valuationCenter_ne_bot (ne_top_of_rankOne hV) hBV')
    have hbm : (⟨b, mem_centerRing_of_mem b.2⟩ : centerRing V hBV') ∈ maximalIdeal _ :=
      (mem_maximalIdeal_centerRing_iff _).2 ((V.valuation_lt_one_iff ⟨b, hBV' b⟩).1 hb)
    rw [← hs'.1, Finset.card_eq_zero.1 h0, Finset.coe_empty, Ideal.span_empty,
      Ideal.mem_bot] at hbm
    exact (hb0 (Subtype.ext (show (b : K) = 0 from congrArg Subtype.val hbm))).elim
  · -- `d = 1`: `R` is a discrete valuation ring, and `rr(V) = 1`.
    obtain ⟨z, rfl⟩ := Finset.card_eq_one.1 h1
    have hz := Finset.mem_singleton_self z
    have hdim : ringKrullDim (centerRing V hBV') = 1 := by
      rw [← hs'.2, Finset.card_singleton, Nat.cast_one]
    have : IsDiscreteValuationRing (centerRing V hBV') :=
      (Algebra.isRegularLocalRing_iff_isDiscreteValuationRing hdim).1 hreg
    have hirr : Irreducible (z : centerRing V hBV') :=
      (IsDiscreteValuationRing.irreducible_iff_uniformizer _).2
        (hs'.1.symm.trans (congrArg Ideal.span (Finset.coe_singleton z)))
    have hval : ∀ a : centerRing V hBV', a ≠ 0 →
        ∃ m : ℕ, V.valuation (a : K) = V.valuation (z : K) ^ m := fun a ha => by
      obtain ⟨m, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hirr
      refine ⟨m, ?_⟩
      rw [MulMemClass.coe_mul, map_mul, (isUnit_centerRing_iff _).1 u.isUnit, one_mul,
        SubmonoidClass.coe_pow, map_pow]
    have hr1 : Module.rank ℚ (ℚ ⊗[ℤ] Additive V.ValueGroupˣ) = 1 := by
      refine le_antisymm (rank_valueGroup_le_one (hne z hz) fun x hx => ?_)
        (Cardinal.one_le_iff_ne_zero.2 (hrr z hz))
      obtain ⟨a, c, hc, rfl⟩ := IsFractionRing.div_surjective (A := centerRing V hBV') x
      obtain ⟨m, hm⟩ := hval a fun ha => hx (by rw [ha, map_zero, zero_div])
      obtain ⟨m', hm'⟩ := hval c (nonZeroDivisors.ne_zero hc)
      refine ⟨(m : ℤ) - m', ?_⟩
      rw [map_div₀, zpow_sub₀ (hne z hz), zpow_natCast, zpow_natCast]
      exact congrArg₂ (· / ·) hm hm'
    exact ⟨B, _, hAB, hB, hBV, hR, hreg, {z}, {z}, hs, subset_rfl,
      by rw [Finset.card_singleton, Nat.cast_one, hr1], hψ⟩
  · -- `d = 2`: `rr(V) ≤ 2` by the inequality of Abhyankar.
    obtain ⟨z₁, z₂, hz12, rfl⟩ := Finset.card_eq_two.1 h2
    have hz₁ : z₁ ∈ ({z₁, z₂} : Finset _) := Finset.mem_insert_self _ _
    have hz₂ : z₂ ∈ ({z₁, z₂} : Finset _) := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    let : Algebra k V := ((algebraMap k K).codRestrict V.toSubring hkV).toAlgebra
    have : IsScalarTower k V K := .of_algebraMap_eq fun _ => rfl
    have hr2 : Module.rank ℚ (ℚ ⊗[ℤ] Additive V.ValueGroupˣ) ≤ 2 :=
      le_self_add.trans ((abhyankar_inequality (k := k) V).trans htr2)
    obtain ⟨r, hr⟩ := Cardinal.lt_aleph0.1 (hr2.trans_lt Cardinal.ofNat_lt_aleph0)
    have hr0 : r ≠ 0 := fun h0 => hrr z₁ hz₁ (by rw [hr, h0, Nat.cast_zero])
    have hr2' : r ≤ 2 := by exact_mod_cast hr ▸ hr2
    rcases (by omega : r = 1 ∨ r = 2) with rfl | rfl
    · -- `rr(V) = 1`: the Euclidean algorithm.
      have hdim : ringKrullDim (centerRing V hBV') = 2 := by
        rw [← hs'.2, h2, Nat.cast_ofNat]
      obtain ⟨a, b, ha, hb, he⟩ := exists_pow_eq_pow_of_rank_le_one (hr.trans Nat.cast_one).le
        (hne z₁ hz₁) (hmem z₁ hz₁).2 (hne z₂ hz₂) (hmem z₂ hz₂).2
      obtain ⟨B', _, hB'V, hBB', hB', s', z, hs'', hzs, hψ'⟩ :=
        exists_monomial_of_valuation_pow_eq htr2 Ψ (a + b) B hBV' hB hdim z₁ z₂ a b
          (by rw [← hs'.1, Finset.coe_pair]) (hmem z₁ hz₁).1 (hmem z₂ hz₂).1 ha hb le_rfl he
          fun ψ hψΨ => by
            obtain ⟨u, e, rfl⟩ := hψ ψ hψΨ
            exact ⟨u, e z₁, e z₂, by rw [Finset.prod_pair hz12, mul_assoc]⟩
      have : Algebra.FiniteType k B' := (Subalgebra.fg_iff_finiteType B').1 hB'.1
      have : IsNoetherianRing B' := Algebra.FiniteType.isNoetherianRing k B'
      have hreg' : IsRegularLocalRing (centerRing V hB'V) :=
        isRegularLocalRing_of_isRegularSystemOfParameters hs''
      refine ⟨B', (centerRing V hB'V).toSubring, hAB.trans hBB', hB', fun b hb => hB'V ⟨b, hb⟩,
        coe_centerRing V hB'V, hreg', s', {z},
        hs'', Finset.singleton_subset_iff.2 hzs,
        by rw [Finset.card_singleton, hr, Nat.cast_one], fun ψ hψΨ => ?_⟩
      obtain ⟨u, c, hu⟩ := hψ' ψ hψΨ
      exact ⟨u, fun _ => c, by rw [Finset.prod_singleton]; exact hu⟩
    · -- `rr(V) = 2 = d`: the monomials are already in `rr(V)` parameters.
      exact ⟨B, _, hAB, hB, hBV, hR, hreg, {z₁, z₂}, {z₁, z₂}, hs, subset_rfl,
        by rw [h2, hr, Nat.cast_ofNat], hψ⟩

/-- **Proposition 22.3.2 of Volume 10.** Statement `M_2(k)` in the form of the book, with monomials in `rr(V)` members of a regular system of parameters, from the resolution of excellent surfaces [Lip78] (`LipmanSurfaceResolution`) and embedded resolution of curves on regular surfaces [CJS20, Theorem 0.3] (`EmbeddedResolutionOfCurves`).

Steps 1 to 3 give the weak form (`rankOneMonomializationOver_two`), and Steps 4 to 6 the form of the book (`RankOneMonomializationOver.ratRank`). The book assumes that `k` is F-finite of characteristic `p > 0`; the proof uses neither assumption, so `k` is any field. -/
theorem rankOneMonomializationRatRankOver_two (hL : LipmanSurfaceResolution.{u})
    (hC : EmbeddedResolutionOfCurves.{u}) (k : Type u) [Field k] :
    RankOneMonomializationRatRankOver k 2 :=
  (rankOneMonomializationOver_two hL hC k).ratRank le_rfl

/-- **Proposition 22.3.1 of Volume 10, the form of the book.** Statement `M_1(k)` with monomials in `rr(V)` members of a regular system of parameters, for every field `k`. -/
theorem rankOneMonomializationRatRankOver_one (k : Type u) [Field k] :
    RankOneMonomializationRatRankOver k 1 :=
  (rankOneMonomializationOver_one k).ratRank (by norm_num)

end Singularity
