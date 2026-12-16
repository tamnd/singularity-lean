/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.BallLawFamily

/-!
# The push of a push

Let `q` be a coordinate ball on a separable chart (item PC.9 of #1432), `Q` the push of a base `π` along `q` at `X`, and `Q′` the push of `Q` along `q` at `X′`. Then `Q′` is the push of `π` along `q` at the law `X_i + X′_i + [ε_i] X_i X′_i` (`Charts.IsCoordinateBall.push_push`). Both are sums of the small family `Charts.recentreTerm` on pairs `(g, E)`: summing along `g` first gives the push at the law, and summing along `E = (x, y)` and then along `x` gives the push of `Q` at `X′`, by the push of a fraction (`Charts.IsBallPushOf.map_pow_mul`).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal MvPowerSeries

universe u

namespace Singularity.Charts

section Equiv

variable {κ : Type*} [Field κ] {α β : Type*} {x : α → HahnSeries ℝ κ}

/-- A small family reindexed along an equivalence is small. -/
theorem IsSmall.comp_equiv (h : IsSmall x) (e : β ≃ α) : IsSmall (x ∘ e) :=
  fun ε hε => by
    have hf := (h ε hε).preimage (f := ⇑e) e.injective.injOn
    exact hf

/-- A small family reindexed along an equivalence has the same sum. -/
theorem IsSmall.hsum_comp_equiv (h : IsSmall x) (e : β ≃ α) :
    (h.comp_equiv e).family.hsum = h.family.hsum := by
  rw [← HahnSeries.SummableFamily.hsum_equiv e.symm h.family]
  exact ((h.comp_equiv e).hsum_congr fun b => by
    rw [HahnSeries.SummableFamily.Equiv_toFun, Equiv.symm_symm, IsSmall.family_apply]; rfl).symm

end Equiv

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {L : IntermediateField k (HahnSeries ℝ κ)} {d : ℕ} {ξ : Fin d → L} {ε : Fin d → Bool}
  {q : L →ₐ[k] MvPowerSeries (Fin d) L}
  {R : Subalgebra k (HahnSeries ℝ κ)} {hRL : R ≤ L.toSubalgebra} {h : R}
  {hh : IsBallDenominator R hRL q h} {π : R →ₐ[k] HahnSeries ℝ κ} {X X' : Fin d → HahnSeries ℝ κ}

/-- Summing the sums of `Charts.recentreTerm` along `g` over `x` at `y` gives the term of the push of `Q` at `X′`. -/
theorem IsCoordinateBall.fiberSum_recentreTerm (hq : IsCoordinateBall ξ ε q)
    [Algebra.IsSeparable (IntermediateField.adjoin k (Set.range ξ)) L]
    (hπ : ∀ f, absVal (π f) ≤ 1) {m : ℝ≥0} (hm : m < absVal (π h))
    (hX : ∀ i, absVal (X i) ≤ m) {Q : R →ₐ[k] HahnSeries ℝ κ} (hQ : IsBallPushOf hh π X Q)
    (hQh : Q h ≠ 0) {f : R} (h0 : IsSmall (recentreTerm hh π ε X X' f))
    (h1 : IsSmall (h0.fiberSum Prod.snd)) (y : Fin d →₀ ℕ) :
    (h1.comp_equiv Finsupp.sumFinsuppEquivProdFinsupp.symm).fiberSum Prod.snd y =
      ballPushTerm hh Q X' f y := by
  have hπh : π h ≠ 0 := absVal.ne_zero_iff.1 (zero_le.trans_lt hm).ne'
  have hF := isSmall_fracPushTerm hπ hm hX (hq.isBallFraction_coeff hh f y)
  let ι : (Fin d →₀ ℕ) ↪ (Fin d →₀ ℕ) × (Fin d →₀ ℕ) :=
    ⟨fun x => (x, y), fun _ _ h => (Prod.mk.inj h).1⟩
  have hQy : Q ⟨_, hh f y⟩ = Q h ^ y.degree * hF.family.hsum :=
    hQ.map_pow_mul hπ hm hX _ (hh f y)
  have e : Q h ^ y.degree * hF.family.hsum * ((y.prod fun i j => X' i ^ j) / Q h ^ y.degree) =
      (y.prod fun i j => X' i ^ j) * hF.family.hsum := by
    field_simp
  rw [ballPushTerm, hQy, prod_div_pow_eq, e, ← HahnSeries.SummableFamily.hsum_smul,
    ← HahnSeries.SummableFamily.hsum_embDomain (f := ι), IsSmall.fiberSum]
  refine congrArg _ (HahnSeries.SummableFamily.ext fun p => ?_)
  obtain ⟨x', y'⟩ := p
  rw [IsSmall.family_apply]
  dsimp only
  by_cases hy : y' = y
  · subst hy
    rw [ite_eq_left rfl, Function.comp_apply, fiberSum_snd_recentreTerm hq hπh,
      show ((x', y') : (Fin d →₀ ℕ) × (Fin d →₀ ℕ)) = ι x' from rfl,
      HahnSeries.SummableFamily.embDomain_image, HahnSeries.SummableFamily.smul_apply,
      IsSmall.family_apply, HahnSeries.of_symm_smul_of_eq_mul]
    ring
  · rw [HahnSeries.SummableFamily.embDomain_of_notMem_range, ite_eq_right hy]
    rintro ⟨x'', hx''⟩
    exact hy (Prod.mk.inj hx'').2.symm

/-- **The push of a push** (item PC.9 of #1432). On a separable chart, let `Q` be the push of `π` along a coordinate ball `q` at `X`, with `|π| ≤ 1` on `R`, `|X_i|, |X′_i| ≤ m < |π h|` and `Q(h) ≠ 0`. If `Q′` is the push of `Q` at `X′` and `Q″` the push of `π` at the law `X_i + X′_i + [ε_i] X_i X′_i`, then `Q″ = Q′`. -/
theorem IsCoordinateBall.push_push (hq : IsCoordinateBall ξ ε q)
    [Algebra.IsSeparable (IntermediateField.adjoin k (Set.range ξ)) L]
    (hπ : ∀ f, absVal (π f) ≤ 1) {m : ℝ≥0} (hm : m < absVal (π h))
    (hX : ∀ i, absVal (X i) ≤ m) (hX' : ∀ i, absVal (X' i) ≤ m)
    {Q Q' Q'' : R →ₐ[k] HahnSeries ℝ κ} (hQ : IsBallPushOf hh π X Q) (hQh : Q h ≠ 0)
    (hQ' : IsBallPushOf hh Q X' Q') (hQ'' : IsBallPushOf hh π (ballLaw ε X X') Q'') :
    Q'' = Q' := by
  refine AlgHom.ext fun f => ?_
  have h0 := isSmall_recentreTerm (hh := hh) (ε := ε) hπ hm hX hX' f
  have h1 := h0.isSmall_fiberSum Prod.snd
  have h2 := h1.comp_equiv Finsupp.sumFinsuppEquivProdFinsupp.symm
  obtain ⟨s, hs, hsQ⟩ := hQ'' f
  obtain ⟨s', hs', hsQ'⟩ := hQ' f
  rw [← hsQ, ← hsQ', (h0.isSmall_fiberSum Prod.fst).hsum_congr fun g =>
      (hs g).trans (fiberSum_fst_recentreTerm h0 g).symm,
    h0.hsum_fiberSum, ← h0.hsum_fiberSum Prod.snd, ← h1.hsum_comp_equiv
      Finsupp.sumFinsuppEquivProdFinsupp.symm, ← h2.hsum_fiberSum Prod.snd]
  exact ((h2.isSmall_fiberSum Prod.snd).hsum_congr fun y =>
    (hs' y).trans (hq.fiberSum_recentreTerm hπ hm hX hQ hQh h0 h1 y).symm).symm

end Singularity.Charts
