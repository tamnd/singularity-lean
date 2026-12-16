/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.OneVariable.Inside

/-!
# The normalization of the inside wild case

The first claim after Statement 16.6.4 of Volume 10 of the handbook, in the form that the packet count of `Wild/PacketCount.lean` needs (item W7 of the plan on issue #1433). Let `F ⊆ Ω` be a subfield over a field `k` of characteristic `p`, `U ∈ Ω`, `δ = dist(U, F)`, and `(a, j)` a minimal power approximation of `U` over `F` at radius `δ` with `j ≥ 1` and `q = p^j`, so that `σ_0 = |U^q - a| < δ^q`. Assume case W-in: `|U - c| ∈ |F^×|` for every `c ∈ F`.

Then there are `c, b ∈ F` with `R = |b| = |U - c| ≥ δ`, `σ_0 R^q < δ^{2q}`, and `c = 0` or `|U - c| < |U|`. With `T = (U - c)/b`, `a' = (a - c^q)/b^q`, `ω = (δ/R)^q` and `σ = |T^q - a'| = σ_0/R^q`:

1. `|T| = 1`, `|a'| ≤ 1`, `a' ∈ F` and `F(T) = F(U)`;
2. `σ < ω^2`;
3. `|a' - g^p| ≥ ω` for every `g ∈ F`;
4. every zero `τ ∈ Ω` of a non-zero polynomial over `F` of degree less than `q` has `σ < |T - τ|^q`;
5. `ψ(bY + c)` has at most `pot(F, U, ψ)` zeros `τ` with `|τ - T|^q ≤ σ`, for every `ψ ∈ F[Y]`.

Property (4) is the hypothesis of `card_roots_filter_pow_le`, so the packet count applies to `T`, `a'` and `ψ(bY + c)`.

## Main results

* `IsMinimalPowerApproximation.absVal_pow_sub_lt`: for a minimal power approximation `(a, j)` of `U` at radius `dist(U, F)`, every zero `τ` of a non-zero polynomial over `F` of degree less than `q` has `|U^q - a| < |U - τ|^q`.
* `exists_mem_absVal_sub_pow_lt`: the choice of the centre `c`.
* `normalizedGap_lt_sq`: property (2).
* `absVal_normalizedApprox_le_one`: `|a'| ≤ 1`.
* `IsMinimalPowerApproximation.normalizedGap_lt`: property (4).
* `card_roots_comp_filter_le_pot`: property (5).
* `IsMinimalPowerApproximation.exists_normalized`: all of the above for one choice of `c` and `b`.
* `IsKrasnerPair.distance_adjoinOne`: for a Krasner pair `(a, j)` of `(l, U)` with `j ≥ 1`, `dist(U, l(a)) = dist(U, l)`.
* `IsKrasnerPair.exists_normalized`: the normalization for a Krasner pair of a state in case W-in, with `F = l(a)` and `δ = dist(U, l)`.

## Choices

The field is any subfield `F` with `(a, j)` a minimal power approximation over `F` at radius `dist(U, F)`. For a Krasner pair of a state `(l, U)` in case W-in it is `F = l(a)`, and the radius `dist(U, l)` of (K3) is `dist(U, l(a))` since `j ≥ 1`; `IsKrasnerPair.exists_normalized` states this case. The count (5) is bounded by `pot(l(a), U, ψ)` for `ψ` over `l(a)`; the passage to `pot(l, U, ψ)` is left to the proof of Statement X. The disc `D(T, σ^{1/q})` is written `|τ - T|^q ≤ σ`, as in `Wild/PacketCount.lean`. The polynomial `ψ(bY + c)` is `ψ.comp (C b * X + C c)`.

## Proof

If `δ = |U|`, take `c = 0`. Otherwise `δ < |U|`, and since `σ_0 δ^q < δ^{2q}` the bound `σ_0 r^q < δ^{2q}` holds for `r` in an interval `[δ, u)`; a `c ∈ F` with `|U - c| < min(u, |U|)` does it. Case W-in gives `b ∈ F` with `|b| = |U - c|`. Properties (1) and (3) are properties (1), (2) and (4) after Definition 16.6.1 (`OneVariable/Inside.lean`), and (2) is `σ_0 R^q < δ^{2q}` divided by `R^{2q}`. For (4), `(a', j)` is a minimal power approximation of `T` over `F` at radius `dist(T, F) = δ/R` (property (3) after Definition 16.6.1), and a zero `τ` as in (4) has `[F^h(τ) : F^h] < q`, so `|T - τ| ≥ δ/R` by Proposition 15.3.7(1), while `σ < (δ/R)^q`. For (5), the zeros of `ψ(bY + c)` are the `(z - c)/b` for the zeros `z` of `ψ`, and `|(z - c)/b - T|^q ≤ σ` says `|z - U|^q ≤ σ_0 < δ^q`, so `z` lies in the disc `B_F(U)`.

## What is not proved

Everything stated is proved. The remaining claims after Statement 16.6.4 are items W8 to W12 of the plan.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Polynomial Filter Topology

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {F : IntermediateField k (HahnSeries ℝ κ)} {U a : HahnSeries ℝ κ} {p j : ℕ}

/-- Proposition 15.3.7(1) in the form of the packet count: if `(a, j)` is a minimal power approximation of `U` over `F` at radius `dist(U, F)`, then every zero `τ ∈ Ω` of a non-zero `P ∈ F[X]` with `deg P < q` has `|U^q - a| < |U - τ|^q`. -/
theorem IsMinimalPowerApproximation.absVal_pow_sub_lt [IsAlgClosed (HahnSeries ℝ κ)]
    [Fact p.Prime] [CharP k p] (ha : IsMinimalPowerApproximation p F U (distance F U) a j)
    {P : Polynomial F} (hP : P ≠ 0) (hPq : P.natDegree < p ^ j) {τ : HahnSeries ℝ κ}
    (hτ : τ ∈ (P.map (algebraMap F (HahnSeries ℝ κ))).roots) :
    absVal (U ^ p ^ j - a) < absVal (U - τ) ^ p ^ j := by
  obtain ⟨hint, hdeg⟩ := natDegree_minpoly_henselizationIn_lt hP hPq hτ
  exact ha.2.1.2.trans_le (pow_le_pow_left₀ zero_le (ha.le_absVal_sub hint hdeg) _)

/-- The choice of the centre: if `0 < δ = dist(U, F)` and `σ_0 < δ^q`, there is `c ∈ F` with `c = 0` or `|U - c| < |U|`, and with `δ ≤ |U - c|` and `σ_0 |U - c|^q < δ^{2q}`. -/
theorem exists_mem_absVal_sub_pow_lt {q : ℕ} {σ₀ : ℝ≥0} (hδ : 0 < distance F U)
    (hσ : σ₀ < distance F U ^ q) :
    ∃ c ∈ F, (c = 0 ∨ absVal (U - c) < absVal U) ∧ distance F U ≤ absVal (U - c) ∧
      σ₀ * absVal (U - c) ^ q < distance F U ^ q * distance F U ^ q := by
  have hlt : σ₀ * distance F U ^ q < distance F U ^ q * distance F U ^ q :=
    mul_lt_mul_of_pos_right hσ (pow_pos hδ q)
  rcases (distance_le_absVal (F := F) (U := U)).eq_or_lt with h | h
  · exact ⟨0, zero_mem F, Or.inl rfl, by rw [sub_zero, h], by rwa [sub_zero, ← h]⟩
  · have hs : {r : ℝ≥0 | σ₀ * r ^ q < distance F U ^ q * distance F U ^ q} ∈ 𝓝 (distance F U) :=
      (isOpen_lt (continuous_const.mul (continuous_pow q)) continuous_const).mem_nhds hlt
    obtain ⟨u, hδu, hsub⟩ := exists_Ico_subset_of_mem_nhds hs ⟨_, h⟩
    obtain ⟨c, hc, hcU⟩ := exists_lt_of_distance_lt (lt_min hδu h)
    have hcδ : distance F U ≤ absVal (U - c) := distance_le hc
    exact ⟨c, hc, Or.inr (hcU.trans_le (min_le_right _ _)), hcδ,
      hsub ⟨hcδ, hcU.trans_le (min_le_left _ _)⟩⟩

variable {c b : HahnSeries ℝ κ}

/-- Property (2) of the normalization: if `|b| = |U - c|` and `σ_0 |b|^q < δ^{2q}`, then `σ < ω^2` for `ω = (δ / |b|)^q`. -/
theorem normalizedGap_lt_sq [Fact p.Prime] [CharP k p] {δ : ℝ≥0} (hb0 : b ≠ 0)
    (hb : absVal b = absVal (U - c))
    (h : absVal (U ^ p ^ j - a) * absVal b ^ p ^ j < δ ^ p ^ j * δ ^ p ^ j) :
    normalizedGap p j U a c b < ((δ / absVal b) ^ p ^ j) ^ 2 := by
  have hR : 0 < absVal b ^ p ^ j := pow_pos (absVal_pos_of_ne_zero hb0) _
  rw [normalizedGap_eq (k := k) hb0 hb, ← hb, div_pow, sq, div_mul_div_comm,
    ← mul_div_mul_right (absVal (U ^ p ^ j - a)) (absVal b ^ p ^ j) hR.ne',
    div_lt_div_iff_of_pos_right (mul_pos hR hR)]
  exact h

/-- Property (1) of the normalization: `|a'| ≤ 1`, since `|T^q| = 1` and `|T^q - a'| = σ < 1`. -/
theorem absVal_normalizedApprox_le_one [Fact p.Prime] [CharP k p]
    (ha : IsPowerApproximant p F U (distance F U) j a) (hc : c ∈ F) (hb0 : b ≠ 0)
    (hb : absVal b = absVal (U - c)) : absVal (normalizedApprox p j a c b) ≤ 1 := by
  have h := Valuation.map_sub absVal (normalizedVar U c b ^ p ^ j)
    (normalizedVar U c b ^ p ^ j - normalizedApprox p j a c b)
  rw [sub_sub_cancel, map_pow, absVal_normalizedVar hb0 hb, one_pow] at h
  exact h.trans (max_le le_rfl (normalizedGap_lt_one (k := k) ha hc hb0 hb).le)

/-- Property (4) of the normalization: every zero `τ ∈ Ω` of a non-zero `P ∈ F[X]` with `deg P < q` has `σ < |T - τ|^q`. This is the hypothesis of the packet count `card_roots_filter_pow_le` for `T` and `a'`. -/
theorem IsMinimalPowerApproximation.normalizedGap_lt [IsAlgClosed (HahnSeries ℝ κ)]
    [Fact p.Prime] [CharP k p] (ha : IsMinimalPowerApproximation p F U (distance F U) a j)
    (hc : c ∈ F) (hb : b ∈ F) (hb0 : b ≠ 0) {P : Polynomial F} (hP : P ≠ 0)
    (hPq : P.natDegree < p ^ j) {τ : HahnSeries ℝ κ}
    (hτ : τ ∈ (P.map (algebraMap F (HahnSeries ℝ κ))).roots) :
    normalizedGap p j U a c b < absVal (normalizedVar U c b - τ) ^ p ^ j := by
  have h := ha.normalized hc hb hb0
  rw [← distance_normalizedVar hc hb hb0] at h
  exact h.absVal_pow_sub_lt hP hPq hτ

/-- Property (5) of the normalization: if `|b| = |U - c|` and `|U^q - a| < dist(U, F)^q`, then `ψ(bY + c)` has at most `pot(F, U, ψ)` zeros `τ` with `|τ - T|^q ≤ σ`, counted with multiplicity. -/
theorem card_roots_comp_filter_le_pot [Fact p.Prime] [CharP k p] {c b : F} (hb0 : b ≠ 0)
    (hb : absVal (b : HahnSeries ℝ κ) = absVal (U - (c : HahnSeries ℝ κ)))
    (hσ : absVal (U ^ p ^ j - a) < distance F U ^ p ^ j) (ψ : Polynomial F) :
    Multiset.card (((ψ.comp (C b * X + C c)).map (algebraMap F (HahnSeries ℝ κ))).roots.filter
      fun τ => absVal (τ - normalizedVar U c b) ^ p ^ j ≤ normalizedGap p j U a c b) ≤
      pot F U ψ := by
  classical
  have hb0' : (b : HahnSeries ℝ κ) ≠ 0 := by exact_mod_cast hb0
  have hR : 0 < absVal (b : HahnSeries ℝ κ) ^ p ^ j := pow_pos (absVal_pos_of_ne_zero hb0') _
  have key : ∀ z : HahnSeries ℝ κ,
      Ring.inverse (b : HahnSeries ℝ κ) * (z - c) - normalizedVar U c b = (z - U) / b := by
    intro z
    rw [Ring.inverse_eq_inv', normalizedVar, inv_mul_eq_div, div_sub_div_same, sub_sub_sub_cancel_right]
  rw [Polynomial.map_comp, Polynomial.map_add, Polynomial.map_mul, map_C, map_C, Polynomial.map_X,
    roots_comp_C_mul_X_add_C _ _ _ (IsUnit.mk0 _ (by simpa using hb0')), Multiset.filter_map,
    Multiset.card_map, pot]
  refine Multiset.card_le_card (Multiset.monotone_filter_right _ fun z hz c' hc' => ?_)
  simp only [Function.comp_apply, IntermediateField.algebraMap_apply, key, map_div₀,
    div_pow] at hz
  rw [normalizedGap_eq (k := k) hb0' hb, ← hb, div_le_div_iff_of_pos_right hR] at hz
  have h := lt_of_pow_lt_pow_left₀ _ zero_le (hz.trans_lt hσ)
  rw [Valuation.map_sub_swap] at h
  exact h.trans_le (distance_le hc')

/-- **The normalization of the inside wild case**, the first claim after Statement 16.6.4 in the form used by the packet count. Let `(a, j)` be a minimal power approximation of `U` over `F` at radius `δ = dist(U, F)` with `j ≥ 1`, `q = p^j`, and assume case W-in, `|U - c| ∈ |F^×|` for every `c ∈ F`. Then there are `c, b ∈ F` with `R = |b| = |U - c| ≥ δ`, `c = 0` or `|U - c| < |U|`, and `σ_0 R^q < δ^{2q}` for `σ_0 = |U^q - a|`, such that for `T = (U - c)/b`, `a' = (a - c^q)/b^q`, `σ = |T^q - a'|` and `ω = (δ/R)^q`: `|T| = 1`, `|a'| ≤ 1`, `a' ∈ F`, `F(T) = F(U)`, `σ = σ_0 / R^q`, `σ < ω^2`, `|a' - g^p| ≥ ω` for `g ∈ F`, every zero `τ` of a non-zero polynomial over `F` of degree less than `q` has `σ < |T - τ|^q`, and `ψ(bY + c)` has at most `pot(F, U, ψ)` zeros `τ` with `|τ - T|^q ≤ σ`. -/
theorem IsMinimalPowerApproximation.exists_normalized [IsAlgClosed (HahnSeries ℝ κ)]
    [Fact p.Prime] [CharP k p] (ha : IsMinimalPowerApproximation p F U (distance F U) a j)
    (hj : 1 ≤ j) (hin : ∀ c ∈ F, absVal (U - c) ∈ valueSet F) (ψ : Polynomial F) :
    ∃ c b : F, b ≠ 0 ∧ absVal (b : HahnSeries ℝ κ) = absVal (U - (c : HahnSeries ℝ κ)) ∧
      (c = 0 ∨ absVal (U - (c : HahnSeries ℝ κ)) < absVal U) ∧
      distance F U ≤ absVal (b : HahnSeries ℝ κ) ∧
      absVal (U ^ p ^ j - a) * absVal (b : HahnSeries ℝ κ) ^ p ^ j <
        distance F U ^ p ^ j * distance F U ^ p ^ j ∧
      absVal (normalizedVar U c b) = 1 ∧ absVal (normalizedApprox p j a c b) ≤ 1 ∧
      normalizedApprox p j a c b ∈ F ∧ adjoinOne F (normalizedVar U c b) = adjoinOne F U ∧
      normalizedGap p j U a c b = absVal (U ^ p ^ j - a) / absVal (b : HahnSeries ℝ κ) ^ p ^ j ∧
      normalizedGap p j U a c b < ((distance F U / absVal (b : HahnSeries ℝ κ)) ^ p ^ j) ^ 2 ∧
      (∀ g ∈ F, (distance F U / absVal (b : HahnSeries ℝ κ)) ^ p ^ j ≤
        absVal (normalizedApprox p j a c b - g ^ p)) ∧
      (∀ P : Polynomial F, P ≠ 0 → P.natDegree < p ^ j →
        ∀ τ ∈ (P.map (algebraMap F (HahnSeries ℝ κ))).roots,
          normalizedGap p j U a c b < absVal (normalizedVar U c b - τ) ^ p ^ j) ∧
      Multiset.card (((ψ.comp (C b * X + C c)).map (algebraMap F (HahnSeries ℝ κ))).roots.filter
        fun τ => absVal (τ - normalizedVar U c b) ^ p ^ j ≤ normalizedGap p j U a c b) ≤
        pot F U ψ := by
  obtain ⟨c, hc, hc0, hcδ, hcσ⟩ := exists_mem_absVal_sub_pow_lt ha.1 ha.2.1.2
  obtain ⟨b, hb, hb0, hbU⟩ := hin c hc
  have hb0' : (⟨b, hb⟩ : F) ≠ 0 := fun h => hb0 (congrArg Subtype.val h)
  refine ⟨⟨c, hc⟩, ⟨b, hb⟩, hb0', hbU, ?_, hbU ▸ hcδ, hbU ▸ hcσ,
    absVal_normalizedVar hb0 hbU, absVal_normalizedApprox_le_one ha.2.1 hc hb0 hbU,
    normalizedApprox_mem ha.2.1.1 hc hb, adjoinOne_normalizedVar hc hb hb0,
    hbU ▸ normalizedGap_eq (k := k) hb0 hbU, normalizedGap_lt_sq (k := k) hb0 hbU (hbU ▸ hcσ),
    fun g hg => ha.le_absVal_normalizedApprox_sub_pow hj hc hb hb0 hg,
    fun P hP hPq τ hτ => ha.normalizedGap_lt hc hb hb0 hP hPq hτ,
    card_roots_comp_filter_le_pot hb0' hbU ha.2.1.2 ψ⟩
  rcases hc0 with rfl | h
  · exact Or.inl rfl
  · exact Or.inr h

/-- For a Krasner pair `(a, j)` of `(l, U)` with `j ≥ 1`, the distance of `U` from `l(a)` is the distance `δ` of `U` from `l`: by (K3) no `c ∈ l(a)` has `|U - c| < δ`, since it would be a level `0` approximant at radius `δ`. -/
theorem IsKrasnerPair.distance_adjoinOne {l : IntermediateField k (HahnSeries ℝ κ)}
    (hK : IsKrasnerPair p l U a j) (hj : 1 ≤ j) : distance (adjoinOne l a) U = distance l U := by
  refine le_antisymm (le_distance_iff.2 fun c hc => distance_le (le_adjoinOne l a hc))
    (le_distance_iff.2 fun c hc => not_lt.1 fun h => ?_)
  exact hK.isMinimalPowerApproximation.2.2 0 (by omega) c ⟨hc, by simpa using h⟩

/-- **The normalization of the inside wild case** for a Krasner pair `(a, j)` of a state `(l, U)` in case W-in, with `F = l(a)`, `δ = dist(U, l)`, `q = p^j` and `σ_0 = |U^q - a|`: `IsMinimalPowerApproximation.exists_normalized` at radius `δ`, which is `dist(U, l(a))` by `IsKrasnerPair.distance_adjoinOne`. -/
theorem IsKrasnerPair.exists_normalized [IsAlgClosed (HahnSeries ℝ κ)] [Fact p.Prime] [CharP k p]
    {l : IntermediateField k (HahnSeries ℝ κ)} (hK : IsKrasnerPair p l U a j)
    (hW : IsCaseWIn l U a j) (ψ : Polynomial (adjoinOne l a)) :
    ∃ c b : adjoinOne l a, b ≠ 0 ∧
      absVal (b : HahnSeries ℝ κ) = absVal (U - (c : HahnSeries ℝ κ)) ∧
      (c = 0 ∨ absVal (U - (c : HahnSeries ℝ κ)) < absVal U) ∧
      distance l U ≤ absVal (b : HahnSeries ℝ κ) ∧
      absVal (U ^ p ^ j - a) * absVal (b : HahnSeries ℝ κ) ^ p ^ j <
        distance l U ^ p ^ j * distance l U ^ p ^ j ∧
      absVal (normalizedVar U c b) = 1 ∧ absVal (normalizedApprox p j a c b) ≤ 1 ∧
      normalizedApprox p j a c b ∈ adjoinOne l a ∧
      adjoinOne (adjoinOne l a) (normalizedVar U c b) = adjoinOne (adjoinOne l a) U ∧
      normalizedGap p j U a c b = absVal (U ^ p ^ j - a) / absVal (b : HahnSeries ℝ κ) ^ p ^ j ∧
      normalizedGap p j U a c b < ((distance l U / absVal (b : HahnSeries ℝ κ)) ^ p ^ j) ^ 2 ∧
      (∀ g ∈ adjoinOne l a, (distance l U / absVal (b : HahnSeries ℝ κ)) ^ p ^ j ≤
        absVal (normalizedApprox p j a c b - g ^ p)) ∧
      (∀ P : Polynomial (adjoinOne l a), P ≠ 0 → P.natDegree < p ^ j →
        ∀ τ ∈ (P.map (algebraMap (adjoinOne l a) (HahnSeries ℝ κ))).roots,
          normalizedGap p j U a c b < absVal (normalizedVar U c b - τ) ^ p ^ j) ∧
      Multiset.card (((ψ.comp (C b * X + C c)).map
        (algebraMap (adjoinOne l a) (HahnSeries ℝ κ))).roots.filter
        fun τ => absVal (τ - normalizedVar U c b) ^ p ^ j ≤ normalizedGap p j U a c b) ≤
        pot (adjoinOne l a) U ψ := by
  have hd := hK.distance_adjoinOne hW.1
  have ha : IsMinimalPowerApproximation p (adjoinOne l a) U (distance (adjoinOne l a) U) a j :=
    hd ▸ hK.isMinimalPowerApproximation
  rw [← hd]
  exact ha.exists_normalized hW.1 hW.2 ψ

end Singularity.Monomialization
