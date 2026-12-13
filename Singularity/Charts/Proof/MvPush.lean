/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.GaussTuple
import Singularity.Charts.Proof.MvRealize

/-!
# The push along a Gauss tuple

The device A tuple of Statement P (item PC.9 of #1432; item T2 of the device A tuple) moves the
field `L` along a tuple `X = (X_i)_{i ∈ σ}`. The realization `Q_X(f) = Σ_e coeff_e ψ(f) X^e` of a
`k`-algebra map `ψ : L → L⟦X⟧` is a `k`-algebra map on a subalgebra `R` on which the coefficients
of `ψ` have size at most `1` (`Charts.mvSubalgebraRealize`). This file extends it to `L` when `R`
has fraction field `L` and `X` is a Gauss tuple of radii `r_i ≤ m < 1`.

**The Gauss lower bound.** At a Gauss tuple each term is at most the sum:
`|coeff_e ψ(f)| r^e ≤ |Q_X(f)|`. The terms of size at least `ε = |coeff_e ψ(f)| r^e` form a finite
set `S`, the tail outside `S` has sum smaller than `ε`, and the head is the value at `X` of the
polynomial `Σ_{d ∈ S} coeff_d ψ(f) Y^d`, whose absolute value is its Gauss norm, at least `ε`.

**The push.** If the constant coefficient of `ψ` is the identity, the term of degree `0` is `f`,
so `|Q_X(f)| ≥ |f|` and `Q_X` is injective on `R`. It extends to a `k`-embedding
`Q_X : L → Ω` with `Q_X(n / d) = Q_X(n) / Q_X(d)` (`Charts.mvPush`), which moves each element of
`R` by at most `m`, and is isometric where `|coeff_e ψ(f)| r^e ≤ |f|` for all `f` and `e`.

## Main definitions and results

* `Charts.absVal_mvRealizeTerm_le_mvRealize`: at a Gauss tuple each term of a small realization is
  at most the realization.
* `Charts.mvSubalgebraRealize_injective`: the realization on `R` is injective.
* `Charts.mvPush`: the push `Q_X : L → Ω`, a `k`-embedding.
* `Charts.mvPush_eq_realize`, `Charts.absVal_mvPush_sub_le`: on `R` it is the realization and
  moves each element by at most `m`.
* `Charts.absVal_mvPush`: it is isometric where `|coeff_e ψ(f)| r^e ≤ |f|`.
-/

open NNReal

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {L : IntermediateField k (HahnSeries ℝ κ)} {σ : Type*}
  {ψ : L →ₐ[k] MvPowerSeries σ L} {X : σ → HahnSeries ℝ κ} {r : σ → ℝ≥0}

/-- At a Gauss tuple of radii `r` the term of degree `e` has absolute value
`|coeff_e ψ(f)| r^e`. -/
theorem absVal_mvRealizeTerm (hX : IsGaussTuple L X r) (f : L) (e : σ →₀ ℕ) :
    absVal (mvRealizeTerm ψ X f e) =
      absVal ((MvPowerSeries.coeff e (ψ f) : L) : HahnSeries ℝ κ) * e.prod fun i n => r i ^ n := by
  rw [mvRealizeTerm, map_mul, map_finsuppProd]
  simp only [map_pow, hX.absVal_eq]

/-- **The Gauss lower bound.** At a Gauss tuple `X`, each term of a small realization is at most
the realization: `|coeff_e ψ(f) X^e| ≤ |Q_X(f)|`. -/
theorem absVal_mvRealizeTerm_le_mvRealize (hX : IsGaussTuple L X r) {f : L}
    (hs : IsSmall (mvRealizeTerm ψ X f)) (e : σ →₀ ℕ) :
    absVal (mvRealizeTerm ψ X f e) ≤ absVal (mvRealize ψ X f) := by
  classical
  rcases eq_or_ne (absVal (mvRealizeTerm ψ X f e)) 0 with h0 | h0
  · rw [h0]
    exact zero_le
  have hpos := pos_iff_ne_zero.2 h0
  set S := (hs _ hpos).toFinset
  have heS : e ∈ S := (Set.Finite.mem_toFinset _).2 le_rfl
  have htail : absVal (mvRealize ψ X f - ∑ d ∈ S, mvRealizeTerm ψ X f d) <
      absVal (mvRealizeTerm ψ X f e) := by
    rw [mvRealize_eq hs]
    exact hs.absVal_hsum_sub_sum_lt hpos fun d hd =>
      not_le.1 fun h => hd ((Set.Finite.mem_toFinset _).2 h)
  set P : MvPolynomial σ L :=
    ∑ d ∈ S, MvPolynomial.monomial d (MvPowerSeries.coeff d (ψ f)) with hPdef
  have hP : MvPolynomial.aeval X P = ∑ d ∈ S, mvRealizeTerm ψ X f d := by
    simp only [hPdef, map_sum, MvPolynomial.aeval_monomial]
    rfl
  have hc : P.coeff e = MvPowerSeries.coeff e (ψ f) := by
    simp [hPdef, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, heS]
  have hhead : absVal (mvRealizeTerm ψ X f e) ≤ absVal (∑ d ∈ S, mvRealizeTerm ψ X f d) := by
    rw [← hP, hX P, absVal_mvRealizeTerm hX, ← hc]
    exact coeff_mul_le_gaussNorm P r e
  rw [← sub_add_cancel (mvRealize ψ X f) (∑ d ∈ S, mvRealizeTerm ψ X f d),
    Valuation.map_add_eq_of_lt_right _ (htail.trans_le hhead)]
  exact hhead

/-- A Gauss tuple of radii `r_i ≤ m` has `|X_i| ≤ m`. -/
theorem IsGaussTuple.absVal_le_of_le {m : ℝ≥0} (hX : IsGaussTuple L X r) (hr : ∀ i, r i ≤ m)
    (i : σ) : absVal (X i) ≤ m :=
  (hX.absVal_eq i).trans_le (hr i)

variable [Finite σ] {R : Subalgebra k L} {m : ℝ≥0}

/-- At a Gauss tuple of radii `r_i ≤ m < 1` the realization on `R` is injective when the
constant coefficient of `ψ` is the identity: `|Q_X(f)| ≥ |f|`. -/
theorem mvSubalgebraRealize_injective (hconst : ∀ f, MvPowerSeries.constantCoeff (ψ f) = f)
    (hR : ∀ f ∈ R, ∀ e, absVal ((MvPowerSeries.coeff e (ψ f) : L) : HahnSeries ℝ κ) ≤ 1)
    (hm : m < 1) (hX : IsGaussTuple L X r) (hr : ∀ i, r i ≤ m) :
    Function.Injective (mvSubalgebraRealize ψ hR hm (hX.absVal_le_of_le hr)) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have h := absVal_mvRealizeTerm_le_mvRealize hX
    (isSmall_mvRealizeTerm hm (hX.absVal_le_of_le hr) (hR x x.2)) 0
  rw [mvRealizeTerm_zero, hconst] at h
  change mvRealize ψ X x = 0 at hx
  rw [hx, map_zero, nonpos_iff_eq_zero, Valuation.zero_iff] at h
  exact Subtype.ext (Subtype.ext h)

/-- **The push along a Gauss tuple.** Let `ψ : L → L⟦X⟧` have constant coefficient the identity,
`R` a subalgebra of `L` with fraction field `L` on which the coefficients of `ψ` have size at
most `1`, and `X` a Gauss tuple of radii `r_i ≤ m < 1` over `L`. The `k`-embedding
`Q_X : L → Ω` which on `R` is the realization `Q_X(f) = Σ_e coeff_e ψ(f) X^e`, so
`Q_X(n / d) = Q_X(n) / Q_X(d)` for `n, d ∈ R`. -/
noncomputable def mvPush (ψ : L →ₐ[k] MvPowerSeries σ L)
    (hconst : ∀ f, MvPowerSeries.constantCoeff (ψ f) = f)
    (hR : ∀ f ∈ R, ∀ e, absVal ((MvPowerSeries.coeff e (ψ f) : L) : HahnSeries ℝ κ) ≤ 1)
    [IsFractionRing R L] (hm : m < 1) (hX : IsGaussTuple L X r) (hr : ∀ i, r i ≤ m) :
    L →ₐ[k] HahnSeries ℝ κ :=
  IsFractionRing.liftAlgHom (K := L) (mvSubalgebraRealize_injective hconst hR hm hX hr)

variable (hconst : ∀ f, MvPowerSeries.constantCoeff (ψ f) = f)
  (hR : ∀ f ∈ R, ∀ e, absVal ((MvPowerSeries.coeff e (ψ f) : L) : HahnSeries ℝ κ) ≤ 1)
  [IsFractionRing R L] (hm : m < 1) (hX : IsGaussTuple L X r) (hr : ∀ i, r i ≤ m)
include hconst hR hm hX hr

/-- On `R` the push is the realization. -/
theorem mvPush_eq_realize {f : L} (hf : f ∈ R) :
    mvPush ψ hconst hR hm hX hr f = mvRealize ψ X f :=
  IsFractionRing.lift_algebraMap (K := L) (mvSubalgebraRealize_injective hconst hR hm hX hr)
    ⟨f, hf⟩

/-- On `R` the push moves each element by at most `m`. -/
theorem absVal_mvPush_sub_le {f : L} (hf : f ∈ R) :
    absVal (mvPush ψ hconst hR hm hX hr f - (f : HahnSeries ℝ κ)) ≤ m := by
  rw [mvPush_eq_realize hconst hR hm hX hr hf]
  exact absVal_mvRealize_sub_le hconst hm (hX.absVal_le_of_le hr) (hR f hf)

/-- On `R` the push keeps absolute values where `|coeff_e ψ(f)| r^e ≤ |f|`: the terms are at
most `|f|`, and the term of degree `0` is `f`. -/
theorem absVal_mvPush_of_mem
    (hnni : ∀ (f : L) (e : σ →₀ ℕ), absVal ((MvPowerSeries.coeff e (ψ f) : L) : HahnSeries ℝ κ) *
      (e.prod fun i n => r i ^ n) ≤ absVal (f : HahnSeries ℝ κ)) {f : L} (hf : f ∈ R) :
    absVal (mvPush ψ hconst hR hm hX hr f) = absVal (f : HahnSeries ℝ κ) := by
  have hs := isSmall_mvRealizeTerm hm (hX.absVal_le_of_le hr) (hR f hf)
  rw [mvPush_eq_realize hconst hR hm hX hr hf]
  refine le_antisymm ?_ ?_
  · rw [mvRealize_eq hs]
    refine absVal_hsum_le _ fun e => ?_
    rw [IsSmall.family_apply, absVal_mvRealizeTerm hX]
    exact hnni f e
  · have h := absVal_mvRealizeTerm_le_mvRealize hX hs 0
    rwa [mvRealizeTerm_zero, hconst] at h

/-- **The push is isometric.** If `|coeff_e ψ(f)| r^e ≤ |f|` for every `f` and `e`, then
`|Q_X(f)| = |f|` for every `f ∈ L`. -/
theorem absVal_mvPush
    (hnni : ∀ (f : L) (e : σ →₀ ℕ), absVal ((MvPowerSeries.coeff e (ψ f) : L) : HahnSeries ℝ κ) *
      (e.prod fun i n => r i ^ n) ≤ absVal (f : HahnSeries ℝ κ)) (f : L) :
    absVal (mvPush ψ hconst hR hm hX hr f) = absVal (f : HahnSeries ℝ κ) := by
  obtain ⟨x, y, -, rfl⟩ := IsFractionRing.div_surjective (A := R) f
  rw [map_div₀, IntermediateField.coe_div, map_div₀, map_div₀,
    absVal_mvPush_of_mem hconst hR hm hX hr hnni (f := algebraMap R L x) x.2,
    absVal_mvPush_of_mem hconst hR hm hX hr hnni (f := algebraMap R L y) y.2]

end Singularity.Charts
