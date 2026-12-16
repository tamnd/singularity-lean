/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.ThetaBallMove
import Singularity.Charts.Proof.FlowFamily
import Singularity.Charts.Proof.AxisLetter

/-!
# Existence of flow translates of ball points

Let `α : L → L⟦X⟧` be a ring hom with constant coefficient the identity, `S ⊆ L` a subring of the closed unit ball of `Ω`, `π : S → Ω` a ball point, and `v ∈ Ω` such that the scaled coefficients `v^e coeff_e α(f)` of every `f ∈ S` lie in `S`. This file shows that for `|c| < 1` the map `f ↦ Σ_e π(v^e coeff_e α(f)) c^e` is a ring hom `S → Ω`, a flow translate of `π` in the sense of `Charts.IsFlowTranslate`, and a ball point. This is item E1-Da β1 of Statement C: integral scaled coefficients give translates inside the unit ball.

For example, take `L = k(t)`, the ring `S` of the chart with coordinate `t`, the Taylor shift `α(f) = f(t + X)`, `v = t` and `π` the inclusion. The terms are `t^e f^{(e)}(t) / e! · c^e`, and their sum is `f(t (1 + c))`.

## Main results

* `Charts.translateTerm`: the terms `π(v^e coeff_e α(f)) c^e`.
* `Charts.isSmall_translateTerm`: for `|c| < 1` the terms form a small family.
* `Charts.translateHom`: the sum of the terms, a ring hom `S → Ω` whenever the terms are small.
* `Charts.isFlowTranslate_translateHom`: it is a flow translate of `π` fixing every element whose coefficients of positive degree vanish.
* `Charts.exists_isFlowTranslate_isBallPoint`: for `|c| < 1` a ball point has a flow translate that is a ball point.
* `Charts.IsAxisFamily.isFlowTranslate`: an axis family at the parameter `z a_{i₀}` restricts to a flow translate of the inclusion, rescaled by `z`, at the parameter `a_{i₀}`.

## The proof

The terms are at most `|c|^e`, because a ball point keeps the closed unit ball. Additivity is additivity of the sum. Multiplicativity is the Cauchy product: `coeff_e α(f g)` is the sum of `coeff_i α(f) coeff_j α(g)` over `i + j = e`, so the family of `f g` is the family of products summed along the antidiagonals (`Charts.hsum_eq_of_antidiagonal`).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

variable {L : IntermediateField k (HahnSeries ℝ κ)} {S : Subring (HahnSeries ℝ κ)}
  {v c : HahnSeries ℝ κ}

/-- The coefficients of `α(f + g)` are the sums of those of `α(f)` and `α(g)`. -/
theorem seriesCoeff_add (α : L →+* PowerSeries L) {f g : Ω} (hf : f ∈ L) (hg : g ∈ L)
    (e : ℕ) : seriesCoeff L α e (f + g) = seriesCoeff L α e f + seriesCoeff L α e g := by
  have hfg : ofAmbient L (f + g) = ofAmbient L f + ofAmbient L g := by
    rw [ofAmbient_of_mem (add_mem hf hg), ofAmbient_of_mem hf, ofAmbient_of_mem hg]
    rfl
  rw [seriesCoeff, seriesCoeff, seriesCoeff, hfg, map_add, map_add, AddMemClass.coe_add]

/-- The coefficient of `X^e` in `α(f g)` is the sum of `coeff_i α(f) coeff_j α(g)` over `i + j = e`. -/
theorem seriesCoeff_mul (α : L →+* PowerSeries L) {f g : Ω} (hf : f ∈ L) (hg : g ∈ L)
    (e : ℕ) : seriesCoeff L α e (f * g) = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal e,
      seriesCoeff L α p.1 f * seriesCoeff L α p.2 g := by
  have hfg : ofAmbient L (f * g) = ofAmbient L f * ofAmbient L g := by
    rw [ofAmbient_of_mem (mul_mem hf hg), ofAmbient_of_mem hf, ofAmbient_of_mem hg]
    rfl
  rw [seriesCoeff, hfg, map_mul, PowerSeries.coeff_mul, AddSubmonoidClass.coe_finsetSum]
  rfl

/-- The coefficients of `α(1)` are those of `1`. -/
theorem seriesCoeff_one (α : L →+* PowerSeries L) (e : ℕ) :
    seriesCoeff L α e 1 = if e = 0 then 1 else 0 := by
  have h1 : ofAmbient L 1 = 1 := ofAmbient_of_mem (one_mem L)
  rw [seriesCoeff, h1, map_one, PowerSeries.coeff_one]
  split_ifs <;> rfl

/-- The terms `π(v^e coeff_e α(f)) c^e` of the flow translate of `π` at `c`. -/
noncomputable def translateTerm (α : L →+* PowerSeries L) (π : S →+* Ω)
    (hint : ∀ f ∈ S, ∀ e, v ^ e * seriesCoeff L α e f ∈ S) (c : Ω) (f : S) (e : ℕ) : Ω :=
  π ⟨_, hint f f.2 e⟩ * c ^ e

variable {α : L →+* PowerSeries L} {π : S →+* HahnSeries ℝ κ}
  {hint : ∀ f ∈ S, ∀ e, v ^ e * seriesCoeff L α e f ∈ S}

/-- For a ball point, the term of degree `e` is at most `|c|^e`. -/
theorem absVal_translateTerm_le {r : ℕ} {z : Fin r → Ω} {η : ℝ≥0} (hπ : IsBallPoint k S z η π)
    (hS1 : ∀ f ∈ S, absVal f ≤ 1) (f : S) (e : ℕ) :
    absVal (translateTerm α π hint c f e) ≤ absVal c ^ e := by
  rw [translateTerm, map_mul, map_pow]
  calc _ ≤ 1 * absVal c ^ e := mul_le_mul' (hπ.absVal_map_le_one (hS1 _ (hint f f.2 e))) le_rfl
    _ = absVal c ^ e := one_mul _

/-- **The terms are small** for `|c| < 1` and a ball point. -/
theorem isSmall_translateTerm {r : ℕ} {z : Fin r → Ω} {η : ℝ≥0} (hπ : IsBallPoint k S z η π)
    (hS1 : ∀ f ∈ S, absVal f ≤ 1) (hc : absVal c < 1) (f : S) :
    IsSmall (translateTerm α π hint c f) :=
  AbsValTendsToZero.isSmall (absValTendsToZero_of_le (C := 1) hc fun e => by
    rw [one_mul]
    exact absVal_translateTerm_le hπ hS1 f e)

theorem translateTerm_add (hSL : ∀ f ∈ S, f ∈ L) (f g : S) (e : ℕ) :
    translateTerm α π hint c (f + g) e =
      translateTerm α π hint c f e + translateTerm α π hint c g e := by
  have h : (⟨_, hint ((f + g : S) : Ω) (f + g).2 e⟩ : S) =
      ⟨_, hint f f.2 e⟩ + ⟨_, hint g g.2 e⟩ :=
    Subtype.ext (show v ^ e * seriesCoeff L α e ((f + g : S) : Ω) =
        v ^ e * seriesCoeff L α e f + v ^ e * seriesCoeff L α e g by
      rw [AddMemClass.coe_add, seriesCoeff_add α (hSL f f.2) (hSL g g.2), mul_add])
  rw [translateTerm, h, map_add, add_mul]
  rfl

theorem translateTerm_mul (hSL : ∀ f ∈ S, f ∈ L) (f g : S) (e : ℕ) :
    translateTerm α π hint c (f * g) e = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal e,
      translateTerm α π hint c f p.1 * translateTerm α π hint c g p.2 := by
  have h : (⟨_, hint ((f * g : S) : Ω) (f * g).2 e⟩ : S) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal e,
        ⟨_, hint f f.2 p.1⟩ * ⟨_, hint g g.2 p.2⟩ := by
    apply Subtype.ext
    show v ^ e * seriesCoeff L α e ((f * g : S) : Ω) = _
    rw [MulMemClass.coe_mul, seriesCoeff_mul α (hSL f f.2) (hSL g g.2), Finset.mul_sum,
      AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun p hp => ?_
    show _ = v ^ p.1 * seriesCoeff L α p.1 f * (v ^ p.2 * seriesCoeff L α p.2 g)
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hp, pow_add]
    ring
  rw [translateTerm, h, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [map_mul, translateTerm, translateTerm, ← Finset.HasAntidiagonal.mem_antidiagonal.1 hp,
    pow_add]
  ring

theorem translateTerm_one (e : ℕ) :
    translateTerm α π hint c 1 e = if e = 0 then 1 else 0 := by
  rcases eq_or_ne e 0 with rfl | he
  · have h : (⟨_, hint ((1 : S) : Ω) (1 : S).2 0⟩ : S) = 1 :=
      Subtype.ext (show v ^ 0 * seriesCoeff L α 0 ((1 : S) : Ω) = ((1 : S) : Ω) by
        rw [OneMemClass.coe_one, pow_zero, one_mul, seriesCoeff_one, ite_eq_left rfl])
    rw [translateTerm, h, map_one, pow_zero, mul_one, ite_eq_left rfl]
  · have h : (⟨_, hint ((1 : S) : Ω) (1 : S).2 e⟩ : S) = 0 :=
      Subtype.ext (show v ^ e * seriesCoeff L α e ((1 : S) : Ω) = ((0 : S) : Ω) by
        rw [OneMemClass.coe_one, seriesCoeff_one, ite_eq_right he, mul_zero, ZeroMemClass.coe_zero])
    rw [translateTerm, h, map_zero, zero_mul, ite_eq_right he]

theorem translateTerm_zero (e : ℕ) : translateTerm α π hint c 0 e = 0 := by
  have h0 : ofAmbient L 0 = 0 := ofAmbient_of_mem (zero_mem L)
  have h : (⟨_, hint ((0 : S) : Ω) (0 : S).2 e⟩ : S) = 0 :=
    Subtype.ext (show v ^ e * seriesCoeff L α e ((0 : S) : Ω) = ((0 : S) : Ω) by
      rw [ZeroMemClass.coe_zero, seriesCoeff, h0, map_zero, map_zero, ZeroMemClass.coe_zero,
        mul_zero])
  rw [translateTerm, h, map_zero, zero_mul]

/-- **The flow translate** `f ↦ Σ_e π(v^e coeff_e α(f)) c^e`, a ring hom `S → Ω` when the terms are small. -/
noncomputable def translateHom (α : L →+* PowerSeries L) (π : S →+* Ω)
    (hint : ∀ f ∈ S, ∀ e, v ^ e * seriesCoeff L α e f ∈ S) (c : Ω) (hSL : ∀ f ∈ S, f ∈ L)
    (hs : ∀ f : S, IsSmall (translateTerm α π hint c f)) : S →+* Ω where
  toFun f := (hs f).family.hsum
  map_one' := by
    show (hs 1).family.hsum = 1
    rw [(hs 1).hsum_eq_sum (s := {0}) fun e he => by
      rw [translateTerm_one, ite_eq_right fun h => he (Finset.mem_singleton.2 h)],
      Finset.sum_singleton, translateTerm_one, ite_eq_left rfl]
  map_mul' f g := by
    show (hs (f * g)).family.hsum = (hs f).family.hsum * (hs g).family.hsum
    rw [← HahnSeries.SummableFamily.hsum_mul]
    refine hsum_eq_of_antidiagonal _ _ fun e => ?_
    rw [IsSmall.family_apply, translateTerm_mul hSL]
    rfl
  map_zero' := by
    show (hs 0).family.hsum = 0
    rw [(hs 0).hsum_eq_sum (s := ∅) fun e _ => translateTerm_zero e, Finset.sum_empty]
  map_add' f g := by
    show (hs (f + g)).family.hsum = (hs f).family.hsum + (hs g).family.hsum
    rw [← HahnSeries.SummableFamily.hsum_add]
    refine ((hs (f + g)).hsum_congr fun e => ?_).symm
    rw [HahnSeries.SummableFamily.add_apply, IsSmall.family_apply, IsSmall.family_apply,
      translateTerm_add hSL]

theorem translateHom_apply (hSL : ∀ f ∈ S, f ∈ L)
    (hs : ∀ f : S, IsSmall (translateTerm α π hint c f)) (f : S) :
    translateHom α π hint c hSL hs f = (hs f).family.hsum :=
  rfl

/-- **The flow translate is a flow translate** of `π` at `c`, fixing each `f ∈ S ∩ Z` whose coefficients of positive degree vanish. -/
theorem isFlowTranslate_translateHom (hα0 : ∀ f : L, PowerSeries.constantCoeff (α f) = f)
    (hSL : ∀ f ∈ S, f ∈ L) (hs : ∀ f : S, IsSmall (translateTerm α π hint c f))
    {Z : Set Ω} (hZ : ∀ f ∈ S, f ∈ Z → ∀ e, 1 ≤ e → seriesCoeff L α e f = 0) :
    IsFlowTranslate L α S v c Z π (translateHom α π hint c hSL hs) := by
  refine ⟨fun f hf => ?_, fun f _ co hco => ?_⟩
  · rw [translateHom_apply, ← HahnSeries.SummableFamily.hsum_single (0 : ℕ) (π f)]
    refine ((hs f).hsum_congr fun e => ?_).symm
    rw [HahnSeries.SummableFamily.single_toFun, translateTerm]
    rcases eq_or_ne e 0 with rfl | he
    · have h0 : (⟨_, hint f f.2 0⟩ : S) = f := Subtype.ext (scaledCoeff_zero hα0 (hSL f f.2))
      rw [Pi.single_eq_same, h0, pow_zero, mul_one]
    · have h0 : (⟨_, hint f f.2 e⟩ : S) = 0 :=
        Subtype.ext (show v ^ e * seriesCoeff L α e (f : Ω) = ((0 : S) : Ω) by
          rw [hZ f f.2 hf e (Nat.one_le_iff_ne_zero.2 he), mul_zero, ZeroMemClass.coe_zero])
      rw [Pi.single_eq_of_ne he, h0, map_zero, zero_mul]
  · have hfun : (fun e => π (co e) * c ^ e) = translateTerm α π hint c f := funext fun e => by
      rw [translateTerm, show (⟨_, hint f f.2 e⟩ : S) = co e from Subtype.ext (hco e).symm]
    rw [hfun]
    exact ⟨hs f, rfl⟩

/-- **A ball point has a translate in the ball** (item E1-Da β1 of Statement C). For `|c| < 1`, a ball point `π` of a ring `S ⊆ L` with `|S| ≤ 1` whose scaled coefficients are integral has a flow translate at `c` that is a ball point with the same bound on `k`. -/
theorem exists_isFlowTranslate_isBallPoint (hα0 : ∀ f : L, PowerSeries.constantCoeff (α f) = f)
    (hk : ∀ (a : k) e, 1 ≤ e → seriesCoeff L α e (algebraMap k Ω a) = 0)
    {r : ℕ} {z : Fin r → Ω} {η : ℝ≥0} (hπ : IsBallPoint k S z η π) (hSL : ∀ f ∈ S, f ∈ L)
    (hS1 : ∀ f ∈ S, absVal f ≤ 1) (hint : ∀ f ∈ S, ∀ e, v ^ e * seriesCoeff L α e f ∈ S)
    (hint_z : ∀ i, z i ∈ S → ∀ e, v ^ e * seriesCoeff L α e (z i) / z i ∈ S)
    {Z : Set Ω} (hZ : ∀ f ∈ S, f ∈ Z → ∀ e, 1 ≤ e → seriesCoeff L α e f = 0)
    (hc : absVal c < 1) :
    ∃ π' : S →+* Ω, IsFlowTranslate L α S v c Z π π' ∧ IsBallPoint k S z η π' := by
  have ht := isFlowTranslate_translateHom (hint := hint) hα0 hSL
    (isSmall_translateTerm hπ hS1 hc) hZ
  exact ⟨_, ht, ht.isBallPoint hα0 hk hπ hSL hS1 hint hint_z hc⟩

/-- **Axis families are flow translates.** An axis family `Φ` of `α` on `R` at the parameter `z a_{i₀}` restricts on a subring `S` with `S ∩ L ⊆ R` to a flow translate of the inclusion of `S`, rescaled by `z`, at the parameter `a_{i₀}`, fixing every element of `S ∩ Z` that `Φ` fixes. The terms match: `coeff_e α(f) (z a_{i₀})^e = (z^e coeff_e α(f)) a_{i₀}^e`. -/
theorem IsAxisFamily.isFlowTranslate {α : L → PowerSeries L} {R : Set Ω} {z : Ω} {N : ℕ}
    {a : Fin N → Ω} {i₀ : Fin N} {Φ : Ω ≃+* Ω} (hΦ : IsAxisFamily L α R z a i₀ Φ)
    (hR : ∀ f ∈ S, f ∈ L → f ∈ R) {Z : Set Ω} (hZ : ∀ f ∈ S, f ∈ Z → Φ f = f) :
    IsFlowTranslate L α S z (a i₀) Z S.subtype (Φ.toRingHom.comp S.subtype) := by
  refine ⟨fun f hf => hZ f f.2 hf, fun f hf co hco => ?_⟩
  obtain ⟨h, hsum⟩ := hΦ.1 f (hR f f.2 hf)
  have hfun : (fun e => S.subtype (co e) * a i₀ ^ e) = axisTerm L α (z * a i₀) f := by
    funext e
    show (co e : Ω) * a i₀ ^ e = axisTerm L α (z * a i₀) f e
    rw [hco e, axisTerm, mul_pow]
    ring
  rw [hfun]
  exact ⟨h, hsum⟩

end Singularity.Charts
