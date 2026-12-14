/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T1TieTheorem
import Singularity.Valuation.T2DistanceKernel

/-!
# The tie obstruction over a general base

This file is part of the Lean work on Target T2 (milestone HR2.1, issue #580). It is item K5 of the kernel of T2: in a defect step over the base `B`, if the indices `1` and `J` are both in the dominant set `M(f)`, then `β_J ∈ pG`. The handbook statement is Volume 9, Theorem 5.7.9 (ties for an admissible element of `Ω_H`), which proves the conclusion of Theorem 5.3.7 again without the theorem of Kaplansky. This file reduces the hypothesis `Singularity.TieObstruction` of `Singularity/Valuation/T1TieTheorem.lean` to one named hypothesis, Step 2 of Theorem 5.7.9, over a general valued field `K`. It does not use a monomial base, a graded `p`-basis or a Hahn representative.

The setting is a tower `K → N → F`. The field `K` is the base after the tame base change of Step 0 of Theorem 5.7.9 (the field `B' = K_{G_λ}^h` of the handbook). The field `N` is the field `N'` of the handbook: it contains the coordinate `t` and the coefficients of `f`, its valuation `wN` is henselian, and it has the value group of `K`. The field `F` is a large field with a valuation `w` that extends `wN`. It contains a root `θ` of `X ^ p - X = f(t)` and the roots of `X ^ p - X - a` for `a ∈ K`. In the handbook `F` is the algebraically closed field `Ω_H`. The valuations are multiplicative, as in the other files of the repository. The element `m₀ ∈ K` has the value `μ = dist(f(t), K)`, in cut form.

## Main definitions

* `Singularity.TieOddPartObstruction K N w p θ`: Step 2 of Theorem 5.7.9 (the contradiction in `N'`). Let the value group of `N` be the value group of `K`. Let `κ, A ∈ K`, let `w(κ) < 1`, let `w(κ)` not be a `p`-th power of a value of `N`, and let the distance of `θ` from `K` be `w(κ) ^ (-1 / p)`, not attained, in cut form. Then the equation `X ^ p - X = κ (θ ^ p - θ - A)` has no root `X ∈ N`. In additive notation: `v(κ) = -μ > 0`, `-μ ∉ pG` and `dist(θ, K) = μ / p`.
* `Singularity.TieOddDistance K w p θ`: the output of the paragraph "The reduction of `w`" of Step 2. Under the same hypotheses on `κ` and `A`, with `g* = κ (θ ^ p - θ - A)`, some `R > 1` has `R ≤ w(g* - ℘(e))` for each `e ∈ K`. In additive notation, `sup_{e ∈ K} v(g* - ℘(e)) < 0`. It involves only `K` and `θ`.
* `Singularity.TieOddReduction K w p θ`: the element `e` of the paragraph "The end" of Step 2. Some `e ∈ K` has `w(g* - ℘(e)) > 1`, and this value is not a `p`-th power of a value of `K`.

## Main results

* `Singularity.one_lt_of_artinSchreier_dist`: the sign of `μ` in Theorem 5.7.9. If `℘(θ) = g`, if the distance of `g` from `K` is at most `M` in cut form, and if `M ≠ 1`, then `M > 1`. In additive notation, `μ ≤ 0` and `μ ≠ 0` give `μ < 0`. The bound `μ ≤ 0` is K4 (Theorem 5.7.5, part 3).
* `Singularity.lt_valuation_sub_pow_of_artinSchreier_dist` and `Singularity.exists_valuation_sub_pow_lt_of_artinSchreier_dist`: Theorem 5.7.5, part 1, read from `g` to `θ`. If the distance of `g` from `K` is `M` in cut form, then the distance of `θ` is `M ^ (1 / p)`, and it is not attained.
* `Singularity.tieObstruction_of_oddPart`: `TieObstruction` for `m = m₀ ∈ K` from `TieOddPartObstruction`, best approximation over `K`, the defect step data and the distance of `f(t)`.
* `Singularity.tie_value_mem_pGroup_of_oddPart`: the tie theorem `β_J ∈ pG` over `K` from `TieOddPartObstruction`. The value of `(D^[J] f)(t)` is the `p`-th power of the value of an element of `K`.
* `Singularity.tieOddReduction_of_oddDistance`: `TieOddReduction` from `TieOddDistance`, best approximation over `K`, the roots of `X ^ p - X - a` in `F` and the residues of `F` in `K`. The proof uses no Hahn field.
* `Singularity.tieOddPartObstruction_of_oddReduction`: `TieOddPartObstruction` from `TieOddReduction`, with Lemma 4.2.21, part 2, and the value group of `N`.
* `Singularity.tieOddPartObstruction_of_oddDistance`: `TieOddPartObstruction` from `TieOddDistance` and the hypotheses above.

## The proof

Let `X ∈ N` with `X ^ p - X = (m₀ ι(c))⁻¹ (f(t) - f(a))`, and let `w(m₀)` not be a `p`-th power of a value of `N`. Put `κ = (m₀ φ(c))⁻¹ ∈ K` and `A = f(a) ∈ K`. The defect step gives `w(θ - b) > 1` for each `b ∈ K` (Claim A of Theorem 5.7.5, `Singularity.one_lt_valuation_sub_of_artinSchreierClosed`). Best approximation over `K` gives the separation K2. So K4 holds: `w(g - a) > 1` for each `a ∈ K`, and the distances of `g` and `θ` correspond. Since `w(m₀) ≠ 1 = w(1) ^ p`, the sign lemma gives `w(m₀) > 1`, so `w(κ) = w(m₀)⁻¹ < 1`. The value `w(κ)` is not a `p`-th power of a value of `N`, because `w(m₀)` is not. The two cut lemmas give the distance of `θ`. The map `N → F` sends the equation of `X` to `X ^ p - X = κ (θ ^ p - θ - A)`. This contradicts `TieOddPartObstruction`. The tie theorem then follows from `Singularity.tie_value_mem_pGroup` (Step 1, Lemma 4.4.1), and the value group hypothesis moves the `p`-th power from `N` to `K`.

## What is not proved

* `TieOddDistance` is not proved here for a general base. It is the part of Step 2 of Theorem 5.7.9 that uses the Hahn field. `Singularity/Valuation/T2TieOddDistance.lean` proves it over the union base of Target T2 with no Hahn field (`Singularity.T2TieOddDistance.tieOddDistance_unionBase`). Over a union base the handbook proves it with the embedding `ι` of Proposition 5.7.4 into the Hahn field `H_{G_λ}` and the map `R` of Lemma 5.3.2. So the handbook proof of Step 2 needs a Hahn embedding of `K(θ)^h`. It needs no extension of `ι` to the root and no theorem of Kaplansky. A proof for a general base would need a replacement for the odd part of `κ θ ^ p`. The rest of Step 2 is proved here: `TieOddDistance` gives `TieOddReduction`, and `TieOddReduction` gives `TieOddPartObstruction`.
* The handbook takes `κ = c x^{-μ}` with `c ∈ k`. Here `κ = (m₀ φ(c))⁻¹` for any `m₀ ∈ K` of the value `μ`. For a union base the two forms differ by a factor `u` with `w(u - 1) < 1`. The term `(u - 1) κ θ ^ p` has a positive distance from `K` and goes into the part `z` of Corollary 4.2.37. This remark is not in the handbook.
* Step 0 of Theorem 5.7.9, the tame base change to `G_λ = G + ℤλ` and the equality `G ∩ pG_λ = pG`, is not in this file. The theorem is stated over the base after the change, as `Singularity.tie_value_mem_pGroup` is. The conclusion is `β_J ∈ pG_λ`.
* The distance `w(m₀) = dist(f(t), K)` is a hypothesis in cut form (`hdist_le`, `hdist_ge`), as in `Singularity.tieObstruction_of_hahn`. K3 (`Singularity.ImmediateOver.exists_valuation_sub_lt_iff_taylorMax`) gives the distance as `min_j (β_j + jλ)`, and this file does not join the two.
* Best approximation over `K` (K1) is a hypothesis, as in `Singularity/Valuation/T2DistanceKernel.lean`. The statement that each element of `N` of value at most `1` is in `℘(N)` (Lemma 4.2.19) and the non-attainment of the distance of `θ` (Lemma 4.2.21, part 3, for the immediate extension `N(θ)`) are hypotheses.
* The reduction does not use that the value group has rank one. The handbook uses rank one in Step 2 through the Hahn field, so only `TieOddDistance` may need it.
* Target T2 is not proved here. Local uniformization in characteristic `p` in dimension 4 or more is open, and this file does not prove it.

## References

* The handbook, Volume 9, Section 5.7 (Theorem 5.7.5, Proposition 5.7.4 and Theorem 5.7.9), Section 4.2 (Corollary 4.2.37 and Remark 4.2.38) and Section 4.4 (Lemma 4.4.1 and Theorem 4.4.2).
-/

open Finset Polynomial

namespace Singularity

section Cut

variable {K F Γ₀ : Type*} [Field K] [Field F] [Algebra K F] [LinearOrderedCommGroupWithZero Γ₀]
  {p : ℕ} [Fact p.Prime] [CharP F p]

/-- **The sign of `μ`.** This is the step "the sign of `μ`" of Volume 9, Theorem 5.7.9 of the handbook. Let `θ ^ p - θ = g`, and let the hypotheses of K4 hold (`Singularity.exists_valuation_pow_lt_of_artinSchreier`). Let the distance of `g` from `K` be at most `M` in cut form: for each `r > M` some `a ∈ K` has `w(g - a) < r`. If `M ≠ 1`, then `M > 1`. In additive notation, `μ ≤ 0` and `μ ≠ 0` give `μ < 0`. -/
theorem one_lt_of_artinSchreier_dist (w : Valuation F Γ₀) {θ g : F} (hθ : θ ^ p - θ = g)
    (hfar : ∀ b : K, 1 < w (θ - algebraMap K F b))
    (hroot : ∀ a : K, ∃ α : F, α ^ p - α = algebraMap K F a)
    (hsep : ∀ α : F, IsAlgebraic K α → ∃ b : K, w (θ - algebraMap K F b) < w (θ - α))
    {M : Γ₀} (hge : ∀ r : Γ₀, M < r → ∃ a : K, w (g - algebraMap K F a) < r) (hM : M ≠ 1) :
    1 < M := by
  refine lt_of_le_of_ne (not_lt.1 fun hlt => ?_) hM.symm
  obtain ⟨a, ha⟩ := hge 1 hlt
  exact absurd (one_lt_valuation_sub_of_artinSchreier w hθ hfar hroot hsep a) (not_lt.2 ha.le)

/-- **The distance of `θ` is not attained.** This is Volume 9, Theorem 5.7.5, part 1, of the handbook, read from `g` to `θ`. Under the hypotheses of K4, let `M ≤ w(g - a)` for each `a ∈ K`. Then `M < w(θ - b) ^ p` for each `b ∈ K`. In additive notation, `v(θ - b) < μ / p`. -/
theorem lt_valuation_sub_pow_of_artinSchreier_dist (w : Valuation F Γ₀) {θ g : F}
    (hθ : θ ^ p - θ = g) (hfar : ∀ b : K, 1 < w (θ - algebraMap K F b))
    (hroot : ∀ a : K, ∃ α : F, α ^ p - α = algebraMap K F a)
    (hsep : ∀ α : F, IsAlgebraic K α → ∃ b : K, w (θ - algebraMap K F b) < w (θ - α))
    {M : Γ₀} (hle : ∀ a : K, M ≤ w (g - algebraMap K F a)) (b : K) :
    M < w (θ - algebraMap K F b) ^ p := by
  obtain ⟨b', hb'⟩ := exists_valuation_sub_artinSchreier_lt w hθ hfar hroot hsep (b ^ p - b)
  rw [valuation_sub_artinSchreier_eq_pow w hθ (hfar b)] at hb'
  exact (hle _).trans_lt hb'

/-- **The distance of `θ` is at most `μ / p`.** This is Volume 9, Theorem 5.7.5, part 1, of the handbook, read from `g` to `θ`. Under the hypotheses of K4, let the distance of `g` from `K` be at most `M` in cut form. Then for each `r > M` some `b ∈ K` has `w(θ - b) ^ p < r`. -/
theorem exists_valuation_sub_pow_lt_of_artinSchreier_dist (w : Valuation F Γ₀) {θ g : F}
    (hθ : θ ^ p - θ = g) (hfar : ∀ b : K, 1 < w (θ - algebraMap K F b))
    (hroot : ∀ a : K, ∃ α : F, α ^ p - α = algebraMap K F a)
    (hsep : ∀ α : F, IsAlgebraic K α → ∃ b : K, w (θ - algebraMap K F b) < w (θ - α))
    {M : Γ₀} (hge : ∀ r : Γ₀, M < r → ∃ a : K, w (g - algebraMap K F a) < r) {r : Γ₀}
    (hr : M < r) : ∃ b : K, w (θ - algebraMap K F b) ^ p < r := by
  obtain ⟨a, ha⟩ := hge r hr
  obtain ⟨b, hb⟩ := exists_valuation_pow_lt_of_artinSchreier w hθ hfar hroot hsep a
  exact ⟨b, hb.trans ha⟩

end Cut

section Obstruction

variable (K N : Type*) {F Γ₀ : Type*} [Field K] [Field N] [Field F] [Algebra K N] [Algebra N F]
  [Algebra K F] [LinearOrderedCommGroupWithZero Γ₀]

/-- **Step 2 of Theorem 5.7.9, the contradiction in `N'`.** This is the named hypothesis of this file, Volume 9, Theorem 5.7.9, Step 2, of the handbook. Let the value group of `N` be the value group of `K`. Let `κ, A ∈ K`, with `w(κ) < 1` and with `w(κ)` not a `p`-th power of a value of `N`. Let `1 < w(κ) w(θ - b) ^ p` for each `b ∈ K`, and for each `r > 1` let some `b ∈ K` have `w(κ) w(θ - b) ^ p < r`. Then no `X ∈ N` has `X ^ p - X = κ (θ ^ p - θ - A)`. In additive notation: `v(κ) = -μ > 0`, `-μ ∉ pG` and `dist(θ, K) = μ / p`, not attained. Over a union base the handbook proves it with the Hahn embedding of Proposition 5.7.4 and the map `R` of Lemma 5.3.2. It is not proved in Lean. -/
def TieOddPartObstruction (w : Valuation F Γ₀) (p : ℕ) (θ : F) : Prop :=
  (∀ y : N, ∃ c : K, w (algebraMap N F y) = w (algebraMap K F c)) →
    ∀ κ A : K, w (algebraMap K F κ) < 1 →
      (∀ y : N, w (algebraMap K F κ) ≠ w (algebraMap N F y) ^ p) →
      (∀ b : K, 1 < w (algebraMap K F κ) * w (θ - algebraMap K F b) ^ p) →
      (∀ r : Γ₀, 1 < r → ∃ b : K, w (algebraMap K F κ) * w (θ - algebraMap K F b) ^ p < r) →
      ∀ X : N, algebraMap N F X ^ p - algebraMap N F X ≠
        algebraMap K F κ * (θ ^ p - θ - algebraMap K F A)

end Obstruction

section Tie

variable {k K N F Γ₀ : Type*} [Field k] [Field K] [Field N] [Field F] [Algebra K N] [Algebra N F]
  [Algebra K F] [IsScalarTower K N F] [LinearOrderedCommGroupWithZero Γ₀] {p : ℕ} [Fact p.Prime]
  [CharP F p]

/-- **The tie obstruction over a general base.** This proves the hypothesis `TieObstruction` of `Singularity.tie_value_mem_pGroup` for `m = m₀ ∈ K`, from the hypothesis `TieOddPartObstruction` (Step 2 of Volume 9, Theorem 5.7.9, of the handbook). Let `K → N → F` be a tower, and let `w` on `F` extend `wN` on `N`. Let `ι = φ` with `φ : k →+* K`, and let `f(a) ∈ K` for each `a ∈ S`. Let `θ ^ p - θ = f(t)` with `θ ∉ N`, let each element of `N` of value at most `1` be in `℘(N)`, and let the distance of `θ` from `K` be not attained. Let each element of `F` algebraic over `K` have a best approximation in `K`, let `F` contain the roots of `X ^ p - X - a` for `a ∈ K`, and let `N` have the value group of `K`. Let the distance of `f(t)` from `K` be `w(m₀)` in cut form. Then `TieObstruction wN ι p f t m₀ S` holds. -/
theorem tieObstruction_of_oddPart (w : Valuation F Γ₀) (wN : Valuation N Γ₀)
    (hNF : ∀ y : N, w (algebraMap N F y) = wN y) (φ : k →+* K) (ι : k →+* N)
    (hι : ∀ a : k, ι a = algebraMap K N (φ a)) (hιv : ∀ a : k, a ≠ 0 → wN (ι a) = 1)
    (f : N[X]) (t : N) (S : Set N) (hS : ∀ a ∈ S, ∃ A : K, f.eval a = algebraMap K N A)
    {θ : F} (hθ : θ ^ p - θ = algebraMap N F (f.eval t))
    (hAS : ∀ u : N, w (algebraMap N F u) ≤ 1 → ∃ r : N, r ^ p - r = u)
    (hθN : ∀ c : N, θ ≠ algebraMap N F c)
    (hnot : ∀ b : K, ∃ b' : K, w (θ - algebraMap K F b') < w (θ - algebraMap K F b))
    (hbest : ∀ α : F, IsAlgebraic K α →
      ∃ b₀ : K, ∀ b : K, w (α - algebraMap K F b₀) ≤ w (α - algebraMap K F b))
    (hroot : ∀ a : K, ∃ α : F, α ^ p - α = algebraMap K F a)
    (hval : ∀ y : N, ∃ c : K, w (algebraMap N F y) = w (algebraMap K F c)) {m₀ : K}
    (hdist_le : ∀ c : K, w (algebraMap K F m₀) ≤ w (algebraMap N F (f.eval t) - algebraMap K F c))
    (hdist_ge : ∀ r : Γ₀, w (algebraMap K F m₀) < r →
      ∃ c : K, w (algebraMap N F (f.eval t) - algebraMap K F c) < r)
    (hodd : TieOddPartObstruction K N w p θ) :
    TieObstruction wN ι p f t (algebraMap K N m₀) S := by
  intro hm c hc a ha X hX
  have hfar : ∀ b : K, 1 < w (θ - algebraMap K F b) :=
    one_lt_valuation_sub_of_artinSchreierClosed w hθ hAS hθN
  have hsep : ∀ α : F, IsAlgebraic K α → ∃ b : K, w (θ - algebraMap K F b) < w (θ - α) :=
    fun _ hα => exists_valuation_sub_lt_of_isAlgebraic_of_bestApprox w hnot hbest hα
  have hKF : ∀ x : K, w (algebraMap K F x) = wN (algebraMap K N x) := fun x => by
    rw [← hNF, ← IsScalarTower.algebraMap_apply]
  -- the value `M = w(m₀)` is not a `p`-th power of a value of `N`, and `M > 1`
  set M := w (algebraMap K F m₀) with hMdef
  have hmN : ∀ y : N, M ≠ w (algebraMap N F y) ^ p := fun y h =>
    hm y (by rw [← hKF, ← hNF]; exact h)
  have hM1 : 1 < M := one_lt_of_artinSchreier_dist w hθ hfar hroot hsep hdist_ge
    (by simpa using hmN 1)
  have hM0 : 0 < M := zero_lt_one.trans hM1
  -- the scaling `κ = (m₀ φ(c))⁻¹`
  have hφv : w (algebraMap K F (φ c)) = 1 := by rw [hKF, ← hι]; exact hιv c hc
  set κ : K := (m₀ * φ c)⁻¹ with hκdef
  have hκN : (algebraMap K N m₀ * ι c)⁻¹ = algebraMap K N κ := by
    rw [hι, ← map_mul, ← map_inv₀]
  have hκM : w (algebraMap K F κ) * M = 1 := by
    rw [hκdef, map_inv₀, map_mul, map_inv₀, Valuation.map_mul, hφv, mul_one, ← hMdef,
      inv_mul_cancel₀ hM0.ne']
  have hMκ : M = (w (algebraMap K F κ))⁻¹ := eq_inv_of_mul_eq_one_right hκM
  have hκ0 : 0 < w (algebraMap K F κ) := zero_lt_iff.2 fun h => by
    rw [h, zero_mul] at hκM
    exact zero_ne_one hκM
  have hκ1 : w (algebraMap K F κ) < 1 := by
    rw [eq_inv_of_mul_eq_one_left hκM]
    exact inv_lt_one_of_one_lt₀ hM1
  -- the equation of `X` in `F`
  obtain ⟨A, hA⟩ := hS a ha
  rw [hκN, hA] at hX
  have hXF : algebraMap N F X ^ p - algebraMap N F X =
      algebraMap K F κ * (θ ^ p - θ - algebraMap K F A) := by
    have h := congrArg (algebraMap N F) hX
    rwa [map_sub, map_pow, map_mul, map_sub, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply, ← hθ] at h
  refine hodd hval κ A hκ1 (fun y hy => hmN y⁻¹ ?_) (fun b => ?_) (fun r hr => ?_) X hXF
  · rw [hMκ, hy, map_inv₀, map_inv₀, inv_pow]
  · calc 1 = w (algebraMap K F κ) * M := hκM.symm
      _ < w (algebraMap K F κ) * w (θ - algebraMap K F b) ^ p :=
        mul_lt_mul_of_pos_left
          (lt_valuation_sub_pow_of_artinSchreier_dist w hθ hfar hroot hsep hdist_le b) hκ0
  · obtain ⟨b, hb⟩ := exists_valuation_sub_pow_lt_of_artinSchreier_dist w hθ hfar hroot hsep
      hdist_ge (lt_mul_of_one_lt_left hM0 hr)
    refine ⟨b, ?_⟩
    calc w (algebraMap K F κ) * w (θ - algebraMap K F b) ^ p
        < w (algebraMap K F κ) * (r * M) := mul_lt_mul_of_pos_left hb hκ0
      _ = r := by rw [mul_left_comm, hκM, mul_one]

/-- **The tie theorem over a general base.** This is the conclusion `β_J ∈ pG` of Volume 9, Theorem 5.7.9, of the handbook, over the base `K` after the tame base change, from the hypothesis `TieOddPartObstruction` (Step 2). Use the hypotheses of `Singularity.tie_value_mem_pGroup` with `m = m₀ ∈ K` other than `TieObstruction`, and the hypotheses of `Singularity.tieObstruction_of_oddPart`. Then the value of `(D^[J] f)(t)` is the `p`-th power of the value of an element of `K`. -/
theorem tie_value_mem_pGroup_of_oddPart [CharP k p] [CharP N p] [IsAlgClosed k]
    (w : Valuation F Γ₀) {wN : Valuation N Γ₀} [HenselianLocalRing wN.valuationSubring]
    (hNF : ∀ y : N, w (algebraMap N F y) = wN y) (φ : k →+* K) (ι : k →+* N)
    (hι : ∀ a : k, ι a = algebraMap K N (φ a)) (hιv : ∀ a : k, a ≠ 0 → wN (ι a) = 1)
    (hres : ∀ y : N, wN y ≤ 1 → ∃ e : k, wN (y - ι e) < 1) (f : N[X]) {d : ℕ}
    (hd : f.natDegree ≤ d) {Λ t : N} (hΛ : Λ ≠ 0) {m₀ : K} (hm : m₀ ≠ 0)
    (hdom : ∀ j ∈ Icc 1 d, wN (tieCoeff f Λ (algebraMap K N m₀) t j) ≤ 1)
    (hpow : ∀ j ∈ Icc 1 d, wN (tieCoeff f Λ (algebraMap K N m₀) t j) = 1 → ∃ i, j = p ^ i)
    (h1 : wN (tieCoeff f Λ (algebraMap K N m₀) t 1) = 1) {J : ℕ} (hJ1 : 1 < J) (hJd : J ≤ d)
    (hJ : wN (tieCoeff f Λ (algebraMap K N m₀) t J) = 1) {S : Set N}
    (happrox : ∀ η₀ : Γ₀, η₀ < 1 → ∃ a ∈ S, ∃ δ : Γ₀, (∀ j ∈ Icc 1 d,
      wN ((hasseDeriv j f).eval a - (hasseDeriv j f).eval t) ≤
        δ * wN ((hasseDeriv j f).eval t)) ∧
      max δ η₀ * max 1 (wN ((t - a) * Λ⁻¹)) ^ d < 1)
    (hS : ∀ a ∈ S, ∃ A : K, f.eval a = algebraMap K N A) {θ : F}
    (hθ : θ ^ p - θ = algebraMap N F (f.eval t))
    (hAS : ∀ u : N, w (algebraMap N F u) ≤ 1 → ∃ r : N, r ^ p - r = u)
    (hθN : ∀ c : N, θ ≠ algebraMap N F c)
    (hnot : ∀ b : K, ∃ b' : K, w (θ - algebraMap K F b') < w (θ - algebraMap K F b))
    (hbest : ∀ α : F, IsAlgebraic K α →
      ∃ b₀ : K, ∀ b : K, w (α - algebraMap K F b₀) ≤ w (α - algebraMap K F b))
    (hroot : ∀ a : K, ∃ α : F, α ^ p - α = algebraMap K F a)
    (hval : ∀ y : N, ∃ c : K, w (algebraMap N F y) = w (algebraMap K F c))
    (hdist_le : ∀ c : K, w (algebraMap K F m₀) ≤ w (algebraMap N F (f.eval t) - algebraMap K F c))
    (hdist_ge : ∀ r : Γ₀, w (algebraMap K F m₀) < r →
      ∃ c : K, w (algebraMap N F (f.eval t) - algebraMap K F c) < r)
    (hodd : TieOddPartObstruction K N w p θ) :
    ∃ c : K, wN ((hasseDeriv J f).eval t) = w (algebraMap K F c) ^ p := by
  have hmN : algebraMap K N m₀ ≠ 0 := (_root_.map_ne_zero _).2 hm
  obtain ⟨y, hy⟩ := tie_value_mem_pGroup f hd hΛ hmN ι hιv hres hdom hpow h1 hJ1 hJd hJ happrox
    (tieObstruction_of_oddPart w wN hNF φ ι hι hιv f t S hS hθ hAS hθN hnot hbest hroot hval
      hdist_le hdist_ge hodd)
  obtain ⟨c, hc⟩ := hval y
  exact ⟨c, by rw [hy, ← hNF, hc]⟩

end Tie

section OddDistance

variable (K : Type*) {F Γ₀ : Type*} [Field K] [Field F] [Algebra K F]
  [LinearOrderedCommGroupWithZero Γ₀]

/-- **The odd part is far from `℘(K)`.** This is the named hypothesis of the second part of this file. It is the output of the paragraph "The reduction of `w`" of Volume 9, Theorem 5.7.9, Step 2, of the handbook, with Lemma 5.3.2, part 2. Let `κ, A ∈ K` satisfy the hypotheses of `TieOddPartObstruction`, with the `p`-th powers of the values of `K`, and put `g* = κ (θ ^ p - θ - A)`. Then some `R > 1` has `R ≤ w(g* - ℘(e))` for each `e ∈ K`. In additive notation, `sup_{e ∈ K} v(g* - ℘(e)) < 0`. Over a union base the handbook gets it from the Hahn embedding of Proposition 5.7.4 and the map `R` of Lemma 5.3.2: `R(ι(g*)) ≠ 0` has the value `δ < 0`, `R(℘(e)) = 0` for `e ∈ B'`, and part 2 gives `v(g* - ℘(e)) ≤ δ`. The identity `R(℘(e)) = 0` follows from `R(e ^ p) = R(e)`, and the handbook does not state it. It is not proved in Lean. -/
def TieOddDistance (w : Valuation F Γ₀) (p : ℕ) (θ : F) : Prop :=
  ∀ κ A : K, w (algebraMap K F κ) < 1 →
    (∀ c : K, w (algebraMap K F κ) ≠ w (algebraMap K F c) ^ p) →
    (∀ b : K, 1 < w (algebraMap K F κ) * w (θ - algebraMap K F b) ^ p) →
    (∀ r : Γ₀, 1 < r → ∃ b : K, w (algebraMap K F κ) * w (θ - algebraMap K F b) ^ p < r) →
    ∃ R : Γ₀, 1 < R ∧ ∀ e : K,
      R ≤ w (algebraMap K F κ * (θ ^ p - θ - algebraMap K F A) - algebraMap K F (e ^ p - e))

/-- **The element `e` of the end of Step 2.** This is the conclusion of the paragraph "The end" of Volume 9, Theorem 5.7.9, Step 2, of the handbook, before the use of Lemma 4.2.21. Let `κ, A ∈ K` satisfy the hypotheses of `TieOddPartObstruction`, with the `p`-th powers of the values of `K`, and put `g* = κ (θ ^ p - θ - A)`. Then some `e ∈ K` has `w(g* - ℘(e)) > 1`, and this value is not the `p`-th power of a value of `K`. In additive notation, `δ = v(g* - ℘(e)) < 0` and `δ ∉ pG`. The theorem `Singularity.tieOddReduction_of_oddDistance` proves it from `TieOddDistance`. -/
def TieOddReduction (w : Valuation F Γ₀) (p : ℕ) (θ : F) : Prop :=
  ∀ κ A : K, w (algebraMap K F κ) < 1 →
    (∀ c : K, w (algebraMap K F κ) ≠ w (algebraMap K F c) ^ p) →
    (∀ b : K, 1 < w (algebraMap K F κ) * w (θ - algebraMap K F b) ^ p) →
    (∀ r : Γ₀, 1 < r → ∃ b : K, w (algebraMap K F κ) * w (θ - algebraMap K F b) ^ p < r) →
    ∃ e : K,
      1 < w (algebraMap K F κ * (θ ^ p - θ - algebraMap K F A) - algebraMap K F (e ^ p - e)) ∧
      ∀ c : K, w (algebraMap K F κ * (θ ^ p - θ - algebraMap K F A) -
        algebraMap K F (e ^ p - e)) ≠ w (algebraMap K F c) ^ p

end OddDistance

section OddReduction

variable {K F Γ₀ : Type*} [Field K] [Field F] [Algebra K F] [LinearOrderedCommGroupWithZero Γ₀]
  {p : ℕ} [Fact p.Prime] [CharP F p]

/-- **The end of Step 2 from the distance of the odd part.** This proves `TieOddReduction` from `TieOddDistance` (Volume 9, Theorem 5.7.9, Step 2, the paragraph "The end", of the handbook). Let each element of `F` that is algebraic over `K` have a best approximation in `K`, let `F` contain the roots of `X ^ p - X - a` for `a ∈ K`, and let each element of `F` of value `1` have a residue in `K`. Choose `b ∈ K` with `w(κ) w(θ - b) ^ p < R`, let `α` be a root of `℘(X) = κ (℘(b) - A)`, and let `e` be a best approximation of `α` in `K`. Then `g* - ℘(e) = ℘(α - e) + κ (θ - b) ^ p - κ (θ - b)`, and the last two terms have a value smaller than `R`. So `w(g* - ℘(e)) = w(α - e) ^ p > 1`. If this value were `w(c) ^ p` with `c ∈ K`, a residue of `(α - e) / c` would give a better approximation of `α`. The proof uses no Hahn field. -/
theorem tieOddReduction_of_oddDistance (w : Valuation F Γ₀) {θ : F}
    (hroot : ∀ a : K, ∃ α : F, α ^ p - α = algebraMap K F a)
    (hbest : ∀ α : F, IsAlgebraic K α →
      ∃ b₀ : K, ∀ b : K, w (α - algebraMap K F b₀) ≤ w (α - algebraMap K F b))
    (hres : ∀ x : F, w x = 1 → ∃ d : K, w (x - algebraMap K F d) < 1)
    (hdist : TieOddDistance K w p θ) : TieOddReduction K w p θ := by
  intro κ A hκ1 hκp hcut1 hcut2
  have hp : p.Prime := Fact.out
  obtain ⟨R, hR1, hR⟩ := hdist κ A hκ1 hκp hcut1 hcut2
  obtain ⟨b, hb⟩ := hcut2 R hR1
  have hκ0 : 0 < w (algebraMap K F κ) := zero_lt_iff.2 fun h => by
    have := hcut1 b
    rw [h, zero_mul] at this
    exact not_lt.2 zero_le_one this
  -- the distance of `θ` from `b` is larger than `1`
  have hε : 1 < w (θ - algebraMap K F b) := by
    by_contra hle
    have h1 : w (θ - algebraMap K F b) ^ p ≤ 1 := pow_le_one' (not_lt.1 hle) p
    have h2 := hcut1 b
    have h3 : w (algebraMap K F κ) * w (θ - algebraMap K F b) ^ p ≤ w (algebraMap K F κ) := by
      exact mul_le_of_le_one_right' h1
    exact absurd (h2.trans_le h3) (not_lt.2 hκ1.le)
  -- the root `α` and its best approximation `e`
  obtain ⟨α, hα⟩ := hroot (κ * (b ^ p - b - A))
  obtain ⟨e, he⟩ := hbest α (isAlgebraic_of_pow_sub_self_eq hα)
  set z := (algebraMap K F κ) * (θ ^ p - θ - algebraMap K F A) - algebraMap K F (e ^ p - e) with hzdef
  set T := (algebraMap K F κ) * (θ - algebraMap K F b) ^ p - (algebraMap K F κ) * (θ - algebraMap K F b) with hTdef
  set U := (α - algebraMap K F e) ^ p - (α - algebraMap K F e) with hUdef
  have hα' : α ^ p - α = (algebraMap K F κ) * (algebraMap K F b ^ p - algebraMap K F b - algebraMap K F A) := by
    rw [hα, map_mul, map_sub, map_sub, map_pow]
  have hzUT : z = U + T := by
    rw [hzdef, hUdef, hTdef, sub_pow_char, sub_pow_char, map_sub, map_pow]
    linear_combination -hα'
  -- the value of `T`
  have hTval : w T = w (algebraMap K F κ) * w (θ - algebraMap K F b) ^ p := by
    have hlt : w ((algebraMap K F κ) * (θ - algebraMap K F b)) < w ((algebraMap K F κ) * (θ - algebraMap K F b) ^ p) := by
      rw [Valuation.map_mul, Valuation.map_mul, map_pow]
      exact mul_lt_mul_of_pos_left (lt_self_pow₀ hε hp.one_lt) hκ0
    rw [hTdef, w.map_sub_eq_of_lt_left hlt, Valuation.map_mul, map_pow]
  have hz : R ≤ w z := hR e
  have hTz : w T < w z := by rw [hTval]; exact hb.trans_le hz
  have hUz : w U = w z := by
    have hU : U = z - T := by rw [hzUT]; ring
    rw [hU, w.map_sub_eq_of_lt_left hTz]
  have hz1 : 1 < w z := hR1.trans_le hz
  have hU1 : 1 < w U := by rw [hUz]; exact hz1
  have hUpow : w (α - algebraMap K F e) ^ p = w U :=
    valuation_pow_eq_of_one_lt_valuation_pow_sub_self w hp.two_le hU1
  refine ⟨e, hz1, fun c hc' => ?_⟩
  have hc : w z = w (algebraMap K F c) ^ p := hc'
  -- a value `w(c) ^ p` gives a better approximation of `α`
  have hαc : w (α - algebraMap K F e) = w (algebraMap K F c) := by
    rw [← pow_left_inj₀ zero_le zero_le hp.ne_zero, hUpow, hUz, hc]
  have hc0 : algebraMap K F c ≠ 0 := by
    intro h0
    rw [h0, Valuation.map_zero] at hαc
    rw [← hUpow, hαc, zero_pow hp.ne_zero] at hU1
    exact not_lt.2 zero_le_one hU1
  have hx1 : w ((α - algebraMap K F e) / algebraMap K F c) = 1 := by
    rw [map_div₀, hαc, div_self ((Valuation.ne_zero_iff w).2 hc0)]
  obtain ⟨d, hd⟩ := hres _ hx1
  have hbetter : w (α - algebraMap K F (e + c * d)) < w (α - algebraMap K F e) := by
    have heq : α - algebraMap K F (e + c * d) =
        algebraMap K F c * ((α - algebraMap K F e) / algebraMap K F c - algebraMap K F d) := by
      rw [map_add, map_mul, mul_sub, mul_div_assoc', mul_comm (algebraMap K F c) (α - _),
        mul_div_assoc, div_self hc0, mul_one]
      ring
    rw [heq, Valuation.map_mul, hαc]
    have hcpos : 0 < w (algebraMap K F c) := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hc0)
    simpa using mul_lt_mul_of_pos_left hd hcpos
  exact absurd (he (e + c * d)) (not_le.2 hbetter)

/-- **The contradiction in `N`.** This proves `TieOddPartObstruction` from `TieOddReduction` (Volume 9, Theorem 5.7.9, Step 2, the last lines of "The end", of the handbook). Let `X ∈ N` be a root of `℘(X) = g*`, and let `e ∈ K` be as in `TieOddReduction`. Then `℘(X - e) = g* - ℘(e)` has a value larger than `1`, so by Lemma 4.2.21, part 2, `w(X - e) ^ p` is this value. Since `N` has the value group of `K`, the value is the `p`-th power of a value of `K`. This is false. -/
theorem tieOddPartObstruction_of_oddReduction {N : Type*} [Field N] [Algebra K N] [Algebra N F]
    [IsScalarTower K N F] (w : Valuation F Γ₀) {θ : F} (hred : TieOddReduction K w p θ) :
    TieOddPartObstruction K N w p θ := by
  intro hval κ A hκ1 hκN hcut1 hcut2 X hX
  have hp : p.Prime := Fact.out
  have hκK : ∀ c : K, w (algebraMap K F κ) ≠ w (algebraMap K F c) ^ p := fun c h =>
    hκN (algebraMap K N c) (by rwa [← IsScalarTower.algebraMap_apply])
  obtain ⟨e, he1, hep⟩ := hred κ A hκ1 hκK hcut1 hcut2
  set Z : F := algebraMap N F (X - algebraMap K N e) with hZ
  have hZeq : Z ^ p - Z = algebraMap K F κ * (θ ^ p - θ - algebraMap K F A) -
      algebraMap K F (e ^ p - e) := by
    rw [hZ, map_sub, ← IsScalarTower.algebraMap_apply, sub_pow_char, ← hX, map_sub, map_pow]
    ring
  have h1 : 1 < w (Z ^ p - Z) := by rw [hZeq]; exact he1
  obtain ⟨c, hc⟩ := hval (X - algebraMap K N e)
  apply hep c
  rw [← hZeq, ← valuation_pow_eq_of_one_lt_valuation_pow_sub_self w hp.two_le h1, hZ, hc]

/-- **Step 2 of Theorem 5.7.9 from the distance of the odd part.** This proves `TieOddPartObstruction` from `TieOddDistance` (Volume 9, Theorem 5.7.9, Step 2, of the handbook), with best approximation over `K`, the roots of `X ^ p - X - a` for `a ∈ K` in `F`, and the residues of `F` in `K`. It joins `Singularity.tieOddReduction_of_oddDistance` and `Singularity.tieOddPartObstruction_of_oddReduction`. -/
theorem tieOddPartObstruction_of_oddDistance {N : Type*} [Field N] [Algebra K N] [Algebra N F]
    [IsScalarTower K N F] (w : Valuation F Γ₀) {θ : F}
    (hroot : ∀ a : K, ∃ α : F, α ^ p - α = algebraMap K F a)
    (hbest : ∀ α : F, IsAlgebraic K α →
      ∃ b₀ : K, ∀ b : K, w (α - algebraMap K F b₀) ≤ w (α - algebraMap K F b))
    (hres : ∀ x : F, w x = 1 → ∃ d : K, w (x - algebraMap K F d) < 1)
    (hdist : TieOddDistance K w p θ) : TieOddPartObstruction K N w p θ :=
  tieOddPartObstruction_of_oddReduction w (tieOddReduction_of_oddDistance w hroot hbest hres hdist)

end OddReduction

end Singularity
