/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.PolynomialReduction
import Singularity.Monomialization.Abhyankar.Inequality

/-!
# Statement C in transcendence degree at most one

A subfield `L` of `Ω` finitely generated over `k` with `trdeg_k L ≤ 1` has corank `0` (`Charts.corank_eq_zero_of_trdeg_le_one`). If the absolute value is nontrivial on `L`, then `rr(L) ≥ 1`. If it is trivial on `L`, then the residue map is a `k`-embedding of `L` into `κ`, so a transcendental element of `L` has a transcendental residue and `s(L) ≥ 1`. This is Proposition 19.2.1 of Volume 10 for the absolute value of `L`.

So in transcendence degree at most `1` no configuration has `cork(K₀) > 0`, and the corank step with polynomial models holds with nothing to prove (`Charts.polynomialPushStepK₀_of_le_one`). With SC21 (`Charts.stableChartPerfectInDim_of_polynomialPushStep`) this gives the perfect form of Statement C for `n ≤ 1` (`Charts.stableChartPerfectInDim_of_le_one`), and Statement C over each perfect field for `n ≤ 1` (`Charts.stableChartOver_of_perfectRing_of_le_one`).

## Main results

* `Charts.corank_eq_zero_of_trdeg_le_one`: `cork(L) = 0` when `L` is finitely generated over `k` and `trdeg_k L ≤ 1`.
* `Charts.polynomialPushStepK₀_of_le_one`: `Charts.PolynomialPushStepK₀ k n G` for `n ≤ 1`.
* `Charts.stableChartPerfectInDim_of_le_one`: `StableChartPerfectInDim p n` for `n ≤ 1`.
* `Charts.stableChartOver_of_perfectRing_of_le_one`: `StableChartOver k n` for a perfect field `k` and `n ≤ 1`.
* `Charts.stableChartOver_of_perfectInDim`: `StableChartOver k n` for a perfect field `k` from
  `StableChartPerfectInDim p n`.
-/

universe u

namespace Singularity.Charts

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- The residue map on a subfield `L` of `Ω` on which the absolute value is at most `1`, as a `k`-algebra map `L → κ`. -/
noncomputable def residueAlgHomOfLeOne (L : IntermediateField k (HahnSeries ℝ κ))
    (hL : ∀ f ∈ L, absVal f ≤ 1) : L →ₐ[k] κ where
  toFun f := residue (f : HahnSeries ℝ κ)
  map_one' := by simpa using Monomialization.residue_C (1 : κ)
  map_mul' f g := Monomialization.residue_mul (hL f f.2) (hL g g.2)
  map_zero' := by simpa using Monomialization.residue_C (0 : κ)
  map_add' f g := Monomialization.residue_add _ _
  commutes' c := by
    show residue (algebraMap k (HahnSeries ℝ κ) c) = algebraMap k κ c
    rw [HahnSeries.algebraMap_apply]
    exact Monomialization.residue_C _

/-- **Proposition 19.2.1 in `Ω`.** A subfield `L` of `Ω` finitely generated over `k` with `trdeg_k L ≤ 1` has corank `0`. If the absolute value is nontrivial on `L`, then `rr(L) ≥ 1`; otherwise the residue map embeds `L` into `κ` over `k`, and `s(L) ≥ 1` when `trdeg_k L = 1`. -/
theorem corank_eq_zero_of_trdeg_le_one {L : IntermediateField k (HahnSeries ℝ κ)} (hL : L.FG)
    (h1 : Algebra.trdeg k L ≤ 1) : corank L = 0 := by
  obtain ⟨hr, hs, -⟩ := ratRank_add_residueTrdeg_le hL
  have ht : (Algebra.trdeg k L).toNat ≤ 1 := by
    simpa using Cardinal.toNat_le_toNat h1 Cardinal.one_lt_aleph0
  rw [corank]
  by_cases h0 : (Algebra.trdeg k L).toNat = 0
  · rw [h0, Nat.zero_sub, Nat.zero_sub]
  suffices h : 1 ≤ (ratRank L).toNat + (residueTrdeg L).toNat by omega
  by_cases hv : ∃ f ∈ L, absVal f ≠ 0 ∧ absVal f ≠ 1
  · obtain ⟨g, hg, hg0, hg1⟩ := hv
    have hg0' : g ≠ 0 := fun h => hg0 (by rw [h, map_zero])
    have hord : g.order ≠ 0 := fun h => hg1 (by rw [absVal_of_ne_zero hg0', h]; simp)
    have hpos : ratRank L ≠ 0 := by
      rw [ratRank, ← pos_iff_ne_zero, rank_pos_iff_exists_ne_zero]
      exact ⟨⟨_, Submodule.subset_span ⟨g, hg, hg0', rfl⟩⟩,
        fun h => hord (congrArg Subtype.val h)⟩
    have := Cardinal.toNat_pos.2 ⟨hpos, hr⟩
    omega
  push Not at hv
  have hle : ∀ f ∈ L, absVal f ≤ 1 := fun f hf => by
    by_cases hf0 : absVal f = 0
    · rw [hf0]; exact zero_le_one
    · exact (hv f hf hf0).le
  obtain ⟨x, hx⟩ : ∃ x : L, Transcendental k x := by
    by_contra! h
    have : Algebra.IsAlgebraic k L := ⟨fun x => not_not.1 (h x)⟩
    exact h0 (by rw [trdeg_eq_zero_iff.2 this, Cardinal.zero_toNat])
  set ψ := residueAlgHomOfLeOne L hle
  have hψ : Function.Injective ψ := ψ.toRingHom.injective
  have hψx : Transcendental k (ψ x) := fun h => hx ((isAlgebraic_algHom_iff ψ hψ).1 h)
  have hmem : ψ x ∈ residueSet L := ⟨x, ⟨x.2, hle x x.2⟩, rfl⟩
  have : Algebra.Transcendental k (IntermediateField.adjoin k (residueSet L)) :=
    ⟨⟨⟨ψ x, IntermediateField.subset_adjoin k _ hmem⟩,
      fun h => hψx (h.algHom (IntermediateField.adjoin k (residueSet L)).val)⟩⟩
  have hs0 : residueTrdeg L ≠ 0 := (trdeg_pos k _).ne'
  have := Cardinal.toNat_pos.2 ⟨hs0, hs⟩
  omega

variable (k) in
/-- **The corank step in transcendence degree at most one.** For `n ≤ 1` no configuration has `cork(K₀) > 0` (`Charts.corank_eq_zero_of_trdeg_le_one`), so `Charts.PolynomialPushStepK₀ k n G` holds for every class `G`. -/
theorem polynomialPushStepK₀_of_le_one {n : ℕ} (hn : n ≤ 1)
    (G : ∀ (κ : Type u) [Field κ] [Algebra k κ], (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop) :
    PolynomialPushStepK₀ k n G := by
  intro κ _ _ _ _ _ X hX _ hc
  have h1 : Algebra.trdeg k X.K₀ ≤ 1 := hX.trdeg_le.trans (by exact_mod_cast hn)
  rw [corank_eq_zero_of_trdeg_le_one hX.fg h1] at hc
  exact absurd hc (lt_irrefl 0)

/-- **The perfect form of Statement C for `n ≤ 1`.** SC21 (`Charts.stableChartPerfectInDim_of_polynomialPushStep`) with the corank step of `Charts.polynomialPushStepK₀_of_le_one`. -/
theorem stableChartPerfectInDim_of_le_one {p n : ℕ} [Fact p.Prime] (hn : n ≤ 1) :
    StableChartPerfectInDim.{u} p n :=
  stableChartPerfectInDim_of_polynomialPushStep fun k _ _ _ => polynomialPushStepK₀_of_le_one k hn _

/-- **Statement C over a perfect field for `n ≤ 1`.** Over a perfect field the generic flows near the identity on `k` are those that fix `k` (`groundFixingFlows_eq_nearIdentityFlows`), so this is `Charts.stableChartPerfectInDim_of_le_one`. -/
theorem stableChartOver_of_perfectRing_of_le_one (p : ℕ) [Fact p.Prime] [CharP k p]
    [PerfectRing k p] {n : ℕ} (hn : n ≤ 1) : StableChartOver k n := by
  rw [StableChartOver, ← groundFixingFlows_eq_nearIdentityFlows k p]
  exact stableChartPerfectInDim_of_le_one (p := p) hn k

/-- **Statement C over a perfect field.** Over a perfect field the generic flows near the identity
on `k` are those that fix `k` (`groundFixingFlows_eq_nearIdentityFlows`), so Statement C over `k`
is the perfect form `StableChartPerfectInDim p n` at `k`. -/
theorem stableChartOver_of_perfectInDim (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
    {n : ℕ} (h : StableChartPerfectInDim.{u} p n) : StableChartOver k n := by
  rw [StableChartOver, ← groundFixingFlows_eq_nearIdentityFlows k p]
  exact h k

end Singularity.Charts
