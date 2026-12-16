/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.OrderPInvariants
import Singularity.Flows.Proof.Level.PointTransport

/-!
# Artin-Schreier coordinates separate the orbits of an automorphism of order `p`

This file is step Q6b of Lemma Q of the plan for Statement F (issue #1434). Let `τ` be a unit polydisc automorphism over a spherically complete field `P` of characteristic `p`, let `V` be coordinates of the closed unit polydisc vanishing at the origin with `τ* V a₀ = V a₀ + π` and `τ* V b = V b` for `b ≠ a₀`, where `π ≠ 0` and `|π| < 1`, and let `W m = (X_m^p - π^(p-1) X_m)(V)` for `m = a₀` and `W m = V m` otherwise be the Artin-Schreier family, as in `Singularity.Polydisc.invariant_iff_of_orderP`. Two points `a` and `a'` of the open unit polydisc have the same values of `W` exactly when `a' = τ^k(a)` for some `k < p`.

## Main results

* `Singularity.Polydisc.exists_lt_eq_natCast_mul_of_pow_sub_eq_zero`: in characteristic `p`, the roots of `t^p - π^(p-1) t` are the `k π` with `k < p`.
* `Singularity.Polydisc.inOpenUnitPolydisc_valueAt_iterate`: the iterates `τ^k(a)` of a point of the open unit polydisc stay in it.
* `Singularity.Polydisc.valueAt_artinSchreierSubst_eq_iff`: the values of `W` at `a` and `a'` agree if and only if `a' = τ^k(a)` for some `k < p`.

## Proof

The value of `W` at `a` is the Artin-Schreier substitution evaluated at `v = V(a)`. If `W(a) = W(a')` with `v' = V(a')`, then `v` and `v'` agree off `a₀`, and `t = v'_{a₀} - v_{a₀}` satisfies `t^p - π^(p-1) t = 0` in characteristic `p`. The polynomial `X^p - X` has degree `p` and vanishes at the `p` distinct elements of the prime field, so these are all its roots, and `t = k π` with `k < p`. Since `V(τ^k(a)) = V(a) + k π e_{a₀}`, the points `τ^k(a)` and `a'` have the same image under `V`, which is injective on points. Conversely `W` is fixed by `τ`, so it takes the same value at `a` and `τ^k(a)`. No root of unity or algebraic closure is needed.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

noncomputable section

namespace Singularity

namespace Polydisc

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0} {j : ℕ} {p : ℕ} [Fact p.Prime] [CharP P p]

/-- In characteristic `p`, the roots of `t^p - t` are the elements of the prime field. -/
theorem exists_lt_eq_natCast_of_pow_sub_eq_zero {u : P} (h : u ^ p - u = 0) :
    ∃ k < p, u = (k : P) := by
  by_contra hne
  push Not at hne
  have hdeg := FiniteField.X_pow_card_sub_X_natDegree_eq P (Fact.out : p.Prime).one_lt
  let f : Option (Fin p) → P := fun o => o.elim u fun k => ((k : ℕ) : P)
  have hf : Function.Injective f := by
    rintro (_ | a) (_ | b) hab
    · rfl
    · exact absurd hab (hne b b.2)
    · exact absurd hab.symm (hne a a.2)
    · exact congrArg some (Fin.ext (CharP.natCast_injOn_Iio P p a.2 b.2 hab))
  have h0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero
    (Polynomial.X ^ p - Polynomial.X : Polynomial P) hf (fun o => ?_) (by simp [hdeg])
  · rw [h0, Polynomial.natDegree_zero] at hdeg
    exact (Fact.out : p.Prime).ne_zero hdeg.symm
  · rcases o with _ | a
    · simpa [f] using h
    · simp only [f, Option.elim, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
      rw [← frobenius_def, map_natCast, sub_self]

/-- In characteristic `p`, for `π ≠ 0`, the roots of `t^p - π^(p-1) t` are the `k π` with
`k < p`. -/
theorem exists_lt_eq_natCast_mul_of_pow_sub_eq_zero {π t : P} (hπ0 : π ≠ 0)
    (h : t ^ p - π ^ (p - 1) * t = 0) : ∃ k < p, t = (k : P) * π := by
  obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, (Nat.sub_add_cancel (Fact.out : p.Prime).pos).symm⟩
  have hq' : p - 1 = q := by omega
  set u := t * π⁻¹ with hu
  have ht : t = u * π := by rw [hu, inv_mul_cancel_right₀ hπ0]
  rw [hq', ht] at h
  have hpu : π ^ p * (u ^ p - u) = 0 := by
    rw [← h, hq]
    ring
  obtain ⟨k, hk, hk'⟩ := exists_lt_eq_natCast_of_pow_sub_eq_zero
    ((mul_eq_zero.1 hpu).resolve_left (pow_ne_zero _ hπ0))
  exact ⟨k, hk, by rw [ht, hk']⟩

/-- The iterates `τ^k(a)` of a point `a` of the open unit polydisc under a unit polydisc
automorphism `τ` stay in the open unit polydisc. -/
theorem inOpenUnitPolydisc_valueAt_iterate (hsc : IsSphericallyComplete w)
    {τ : Fin j → MvPowerSeries (Fin j) P} (hτ : IsUnitPolydiscAutomorphism w τ) {a : Fin j → P}
    (ha : InOpenUnitPolydisc w a) (k : ℕ) :
    InOpenUnitPolydisc w fun m => valueAt w a (((compFamily w τ)^[k] fun m => X m) m) :=
  have h := (comp_iterate hsc hτ k).1
  inOpenUnitPolydisc_valueAt hsc h.1 h.2.1 ha

omit [Fact (Nat.Prime p)] [CharP P p] in
/-- The value of the Artin-Schreier family `W` at a point `x` of the open unit polydisc is the
Artin-Schreier substitution evaluated at `V(x)`. -/
theorem valueAt_subst_artinSchreierSubst (hsc : IsSphericallyComplete w)
    {V : Fin j → MvPowerSeries (Fin j) P} (hV : ∀ m, HasIntegralCoeffs w (V m))
    (hV0 : ∀ m, constantCoeff (V m) = 0) {a₀ : Fin j} {π : P} (hπ1 : w π < 1)
    {x : Fin j → P} (hx : InOpenUnitPolydisc w x) (m : Fin j) :
    valueAt w x (subst V (artinSchreierSubst p a₀ π m)) =
      if m = a₀ then valueAt w x (V a₀) ^ p - π ^ (p - 1) * valueAt w x (V a₀)
      else valueAt w x (V m) := by
  have hV0' : ∀ m, w (constantCoeff (V m)) < 1 := fun m => by
    rw [hV0, map_zero]
    exact zero_lt_one
  have hAS := hasIntegralCoeffs_artinSchreierSubst (p := p) a₀ hπ1.le m
  have hv := inOpenUnitPolydisc_valueAt hsc hV hV0' hx
  rw [← comp_eq_subst (w := w) hV0, valueAt_comp hsc hV hV0' hAS.isUnitBounded hx]
  unfold artinSchreierSubst
  split_ifs with hm
  · rw [hm]
    have h := (HasValueAt.pow hsc (hasIntegralCoeffs_X w a₀) hv (hasValueAt_X _ a₀) p).add
      ((hasValueAt_X _ a₀).C_mul (-(π ^ (p - 1))))
    simp only [map_neg, neg_mul, ← sub_eq_add_neg] at h
    exact h.valueAt_eq
  · exact (hasValueAt_X _ m).valueAt_eq

/-- If composition with `τ` adds the constant `π` to a bounded series `f`, then its `k`-th iterate
adds `k π`. -/
theorem iterate_comp_eq_add_C (hsc : IsSphericallyComplete w)
    {τ : Fin j → MvPowerSeries (Fin j) P} (hτ : IsUnitPolydiscAutomorphism w τ)
    {f : MvPowerSeries (Fin j) P} (hf : IsUnitBounded w f) {π : P} (h : comp w τ f = f + C π)
    (k : ℕ) : (comp w τ)^[k] f = f + C ((k : P) * π) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, comp_add hsc hτ.1 hτ.2.1 hf (isUnitBounded_C _), h,
      comp_C hsc hτ.1 hτ.2.1, add_assoc, ← map_add,
      show π + (k : P) * π = ((k + 1 : ℕ) : P) * π by push_cast; ring]

/-- Coordinates of the closed unit polydisc vanishing at the origin are injective on points of
the open unit polydisc. -/
theorem IsUnitPolydiscAutomorphism.eq_of_valueAt_eq (hsc : IsSphericallyComplete w)
    {V : Fin j → MvPowerSeries (Fin j) P} (hV : IsUnitPolydiscAutomorphism w V)
    (hV0 : ∀ m, constantCoeff (V m) = 0) {x x' : Fin j → P} (hx : InOpenUnitPolydisc w x)
    (hx' : InOpenUnitPolydisc w x') (h : ∀ m, valueAt w x (V m) = valueAt w x' (V m)) :
    x = x' := by
  obtain ⟨c₀, -, -, -, hc⟩ := hV.exists_pointInverse hsc
  funext m
  have h1 := (hc x hx).2 m
  have h2 := (hc x' hx').2 m
  simp only [hV0, sub_zero] at h1 h2
  calc x m = valueAt w (fun m => valueAt w x (V m)) (c₀ m) := h1.symm
    _ = valueAt w (fun m => valueAt w x' (V m)) (c₀ m) :=
        congrArg (fun z => valueAt w z (c₀ m)) (funext h)
    _ = x' m := h2

/-- **Separation** (step Q6b of Lemma Q). Over a spherically complete field of characteristic `p`,
let `τ` and `V` be as in `Singularity.Polydisc.invariant_iff_of_orderP`, with the Artin-Schreier
family `W m = (X_m^p - π^(p-1) X_m)(V)` for `m = a₀` and `W m = V m` otherwise. Points `a` and `a'`
of the open unit polydisc have the same values of `W` if and only if `a' = τ^k(a)` for some
`k < p`. -/
theorem valueAt_artinSchreierSubst_eq_iff (hsc : IsSphericallyComplete w)
    {τ V : Fin j → MvPowerSeries (Fin j) P} (hτ : IsUnitPolydiscAutomorphism w τ) {a₀ : Fin j}
    {π : P} (hπ0 : π ≠ 0) (hπ1 : w π < 1) (hV : IsUnitPolydiscAutomorphism w V)
    (hV0 : ∀ m, constantCoeff (V m) = 0) (hVa : comp w τ (V a₀) = V a₀ + C π)
    (hVb : ∀ b, b ≠ a₀ → comp w τ (V b) = V b) {a a' : Fin j → P}
    (ha : InOpenUnitPolydisc w a) (ha' : InOpenUnitPolydisc w a') :
    (∀ m, valueAt w a (subst V (artinSchreierSubst p a₀ π m)) =
        valueAt w a' (subst V (artinSchreierSubst p a₀ π m))) ↔
      ∃ k < p, a' = fun m => valueAt w a (((compFamily w τ)^[k] fun m => X m) m) := by
  have hWτ := comp_subst_artinSchreierSubst hsc hτ hV.1 hV0 hVa hVb
  have hWb : ∀ m, IsUnitBounded w (subst V (artinSchreierSubst p a₀ π m)) := fun m => by
    rw [← comp_eq_subst (w := w) hV0]
    exact (hasIntegralCoeffs_artinSchreierSubst a₀ hπ1.le m).isUnitBounded.comp hV.1
  have hVu : ∀ m, IsUnitBounded w (V m) := fun m => HasIntegralCoeffs.isUnitBounded (hV.1 m)
  constructor
  · intro h
    have hW := fun x hx m => valueAt_subst_artinSchreierSubst (p := p) hsc hV.1 hV0
      (a₀ := a₀) hπ1 (x := x) hx m
    -- the difference of the `a₀`-th coordinates is a root of `t^p - π^(p-1) t`
    have ha₀ := h a₀
    rw [hW a ha, hW a' ha', ite_eq_left rfl, ite_eq_left rfl] at ha₀
    obtain ⟨k, hk, hkv⟩ := exists_lt_eq_natCast_mul_of_pow_sub_eq_zero (p := p) hπ0
      (t := valueAt w a' (V a₀) - valueAt w a (V a₀)) (by
        rw [sub_pow_char]
        linear_combination -ha₀)
    refine ⟨k, hk, (hV.eq_of_valueAt_eq hsc hV0 (inOpenUnitPolydisc_valueAt_iterate hsc hτ
      ha k) ha' fun m => ?_).symm⟩
    have hT := comp_iterate hsc hτ k
    rw [← valueAt_comp hsc hT.1.1 hT.1.2.1 (hVu m) ha,
      ← hT.2 _ (hVu m)]
    by_cases hm : m = a₀
    · rw [hm, iterate_comp_eq_add_C hsc hτ (hVu a₀) hVa,
        ((HasIntegralCoeffs.hasValueAt_valueAt hsc (hV.1 a₀) ha).add
          (hasValueAt_C a _)).valueAt_eq, ← hkv]
      ring
    · have hm' := h m
      rw [hW a ha, hW a' ha', ite_eq_right hm, ite_eq_right hm] at hm'
      rw [Function.iterate_fixed (hVb m hm) k, hm']
  · rintro ⟨k, -, rfl⟩ m
    have hT := comp_iterate hsc hτ k
    rw [← valueAt_comp hsc hT.1.1 hT.1.2.1 (hWb m) ha, ← hT.2 _ (hWb m),
      Function.iterate_fixed (hWτ m) k]

end Polydisc

end Singularity
