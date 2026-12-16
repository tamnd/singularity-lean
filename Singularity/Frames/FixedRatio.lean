/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.CubeCells
import Singularity.Frames.StableMonomial

/-!
# Fixedness at a point passes to the fractions

This file is part of item PC.9 of Statement P on issue #1432. Let `w` be a point of `X^beth` and `θ : K(X) → K(X)⟦T⟧` a ring map with constant coefficient the identity, for example a flow of a link frame or an axis of a torus expansion. Suppose `w` is fixed by `θ` at radius `Λ` on the local ring at the centre: `|θ_n(a)|_w ≤ |a|_w / Λ^n` for every germ `a` there and every `n`. Then the same bound holds for every rational function `q` with `|q|_w ≤ c`: `|θ_n(q)|_w ≤ c / Λ^n` (`LinkFrame.normLE_coeff_of_normLE`). The point may have a kernel, since the bound `|q|_w ≤ c` writes `q = a / b` with `|b|_w > 0`.

The map `θ` acts on the function field. The function field of a normalized blowup `Y` along a stable ideal is the same field through `blowupFieldEquiv`, and the frame on `Y` carries the chain along it. So if `w` is centred on the ring `R` of a chart of `Y`, carried to `K(X)`, the bound on `R` follows from the bound at the centre of `w` on `X` (`LinkFrame.ratSeminorm_coeff_le_of_isCentredOn`). No point of the link of `Y` over `w` is needed.

## The proof

Write `q b = a` with `|b|_w > 0` and `|a|_w ≤ c |b|_w`. Since `θ` is a ring map, `θ(q) θ(b) = θ(a)`, and the coefficient of `T^n` gives `θ_n(q) b = θ_n(a) - Σ_{k < n} θ_k(q) θ_{n-k}(b)`, because `θ_0(b) = b`. By induction on `n`, each term on the right has norm at most `c |b|_w / Λ^n`: the first by fixedness and `|a|_w ≤ c |b|_w`, the others by induction and fixedness at `b`. Dividing by `b` gives the bound.

## An example

Take `k = F_p` and `X = A^3` with coordinates `x, y, z`, boundary `(x)`, and `θ : z ↦ z + T` of radius `Λ = e^(-1)`. Let `w` be centred at the origin, with `|f|_w` the monomial norm of `f(x, 0, z)` for `|x| = |z| = e^(-1)`, so that the kernel of `w` is `(y)`. The point is fixed, since `θ_n` is the Hasse derivative in `z`. On the blowup along `(x, z)`, the chart with `x, z' = z / x, y` has a local ring `R` on which `w` is centred, with `|z'|_w = 1`. For `q = z'`, write `b = x` and `c = 1`: then `θ(z') = z' + T / x` and `|θ_1(z')|_w Λ = 1`, so the bound is attained.

## Main results

* `LinkFrame.normLE_coeff_of_normLE`: `|θ_n(q)|_w ≤ c / Λ^n` when `|q|_w ≤ c` and `w` is fixed by `θ` at `Λ`.
* `LinkFrame.ratSeminorm_coeff_le_of_isCentredOn`: the same on a local subring `R` on which `w` is centred, in the form of the seminorm on fractions.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry PowerSeries

universe u

namespace Singularity

namespace LinkFrame

variable {X : Scheme.{u}} [IsIntegral X] {w : BethPoint X}

/-- **Fixedness passes to the fractions.** Let `θ : K(X) → K(X)⟦T⟧` be a ring map with constant coefficient the identity, and `w` fixed by `θ` at radius `Λ` on the local ring at its centre: `|θ_n(a)|_w ≤ |a|_w / Λ^n`. If `|q|_w ≤ c`, then `|θ_n(q)|_w ≤ c / Λ^n`. -/
theorem normLE_coeff_of_normLE (θ : X.functionField →+* PowerSeries X.functionField)
    (hθ : ∀ q, constantCoeff (θ q) = q) {Λ : ℝ} (hΛ : 0 < Λ)
    (hfix : ∀ (a : X.presheaf.stalk w.centre) (n : ℕ),
      w.NormLE (coeff n (θ (algebraMap _ X.functionField a))) (w.seminorm a / Λ ^ n))
    {q : X.functionField} {c : ℝ} (hq : w.NormLE q c) (n : ℕ) :
    w.NormLE (coeff n (θ q)) (c / Λ ^ n) := by
  have hc := hq.nonneg
  obtain ⟨a, b, hb, hqb, ha⟩ := hq
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have hmul : coeff n (θ q * θ (algebraMap _ X.functionField b)) =
      coeff n (θ (algebraMap _ X.functionField a)) := by
    rw [← map_mul, hqb]
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Nat.sub_self, coeff_zero_eq_constantCoeff_apply, hθ] at hmul
  have hcn : 0 ≤ w.seminorm b * (c / Λ ^ n) :=
    mul_nonneg (apply_nonneg _ _) (div_nonneg hc (pow_pos hΛ n).le)
  have hrest : w.NormLE (∑ k ∈ Finset.range n,
      coeff k (θ q) * coeff (n - k) (θ (algebraMap _ X.functionField b)))
      (w.seminorm b * (c / Λ ^ n)) := by
    refine BethPoint.NormLE.sum hcn fun k hk => ?_
    have hk' := Finset.mem_range.1 hk
    refine ((ih k hk').mul (hfix b (n - k))).mono (le_of_eq ?_)
    rw [div_mul_div_comm, ← pow_add, Nat.add_sub_cancel' hk'.le]
    ring
  have hA : w.NormLE (coeff n (θ (algebraMap _ X.functionField a)))
      (w.seminorm b * (c / Λ ^ n)) := by
    refine (hfix a n).mono ?_
    rw [mul_div_assoc', mul_comm (w.seminorm b) c]
    exact div_le_div_of_nonneg_right ha (pow_pos hΛ n).le
  refine BethPoint.NormLE.of_algebraMap_mul hb ?_
  have e : algebraMap _ X.functionField b * coeff n (θ q) =
      coeff n (θ (algebraMap _ X.functionField a)) + -(∑ k ∈ Finset.range n,
        coeff k (θ q) * coeff (n - k) (θ (algebraMap _ X.functionField b))) := by
    rw [← hmul]
    ring
  rw [e]
  exact hA.add hrest.neg

/-- **Fixedness on a ring on which the point is centred.** If `w` is fixed by `θ` at radius `Λ` on the local ring at its centre and centred on the local subring `R` of `K(X)`, then every `q ∈ R` and every coefficient `θ_n(q)` are fractions for `w`, with `|θ_n(q)|_w Λ^n ≤ |q|_w`. -/
theorem ratSeminorm_coeff_le_of_isCentredOn (θ : X.functionField →+* PowerSeries X.functionField)
    (hθ : ∀ q, constantCoeff (θ q) = q) {Λ : ℝ} (hΛ : 0 < Λ)
    (hfix : ∀ (a : X.presheaf.stalk w.centre) (n : ℕ),
      w.NormLE (coeff n (θ (algebraMap _ X.functionField a))) (w.seminorm a / Λ ^ n))
    {R : LocalSubring X.functionField} (hR : w.IsCentredOn R) {q : X.functionField}
    (hq : q ∈ R.toSubring) (n : ℕ) :
    ∃ (h : q ∈ w.ratSubring) (h' : coeff n (θ q) ∈ w.ratSubring),
      w.ratSeminorm ⟨coeff n (θ q), h'⟩ * Λ ^ n ≤ w.ratSeminorm ⟨q, h⟩ := by
  obtain ⟨h, -⟩ := (w.normLE_iff_ratSeminorm).1 (hR.1 q hq)
  obtain ⟨h', hle⟩ := (w.normLE_iff_ratSeminorm).1 (normLE_coeff_of_normLE θ hθ hΛ hfix
    ((w.normLE_iff_ratSeminorm).2 ⟨h, le_rfl⟩) n)
  exact ⟨h, h', (le_div_iff₀ (pow_pos hΛ n)).1 hle⟩

end LinkFrame

end Singularity
