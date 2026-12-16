/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.Evaluation
import Singularity.Flows.Proof.Level.Hull
import Singularity.Flows.Proof.Level.Isometric.TaylorMap

/-!
# Taylor maps at a displacement

This file belongs to item F36 of the plan for Statement F (issue #1434). Let `x` be a finite
`p`-basis of a field `K` of characteristic `p`, and let `f, f' : K → E` be ring maps into a
spherically complete valued field `E` of characteristic `p` with `x` orthonormal for `|f(·)|`. If
`f'` is close to `f` on all of `K`, `|f'(g) - f(g)| ≤ r |f(g)|` for some `r < 1`, then `f'` is the
Taylor map followed by `f`, evaluated at the displacement `d_i = f'(x_i) - f(x_i)`:
`f'(g) = ∑_I f(D^(I) g) d^I`.

## Main results

* `Singularity.IsRingPBasis.hasValueAt_taylorMap_of_close`: a ring map `f'` close to `f` on all
  of `K` is the value of the Taylor map followed by `f` at the displacement `f'(x) - f(x)`.
* `Singularity.IsOrthonormalPBasis.hasValueAt_taylorMap_of_close`: the same for a subfield `K'`
  of `E` with an orthonormal `p`-basis `u` and a ring map `f'` close to the inclusion.
* `Singularity.IsOrthonormalPBasis.isRingPBasis`: an orthonormal `p`-basis is a `p`-basis of the
  ring.

## Proof

The displacement `d` has `|d_i| ≤ r < 1`, since `|f(x_i)| = 1`. The coefficients of the Taylor
map are at most `|f(g)|`, so its values at `d` define a ring map `ψ : K → E`, with
`ψ(x_i) = f(x_i) + d_i = f'(x_i)` and `|ψ(g) - f(g)| ≤ r |f(g)|`. Hence
`|f'(g) - ψ(g)| ≤ r |f(g)|`. If `|f'(h) - ψ(h)| ≤ r^(n + 1) |f(h)|` for all `h`, write
`g = ∑_c g_c^p x^c`. Then `f'(g) - ψ(g) = ∑_c (f'(g_c) - ψ(g_c))^p f'(x)^c`, with
`|f'(x_i)| ≤ 1` and `|f(g_c)|^p ≤ |f(g)|` by orthonormality, so
`|f'(g) - ψ(g)| ≤ r^((n + 1) p) |f(g)| ≤ r^(n + 2) |f(g)|`. As `r < 1`, `f' = ψ`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal Singularity.Polydisc

noncomputable section

namespace Singularity

section RingPBasis

variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-- An orthonormal `p`-basis of a field is a `p`-basis of the ring. -/
theorem IsOrthonormalPBasis.isRingPBasis {v : Valuation K ℝ≥0} {τ : ι → K}
    (h : IsOrthonormalPBasis p v τ) : IsRingPBasis p τ :=
  h.1.1.isRingPBasis

end RingPBasis

section Displace

variable {K E : Type*} [Field K] [Field E] {p : ℕ} [hp : Fact p.Prime] [CharP K p] [CharP E p]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι → K}

/-- **Taylor maps at a displacement.** Let `x` be a finite `p`-basis of `K`, orthonormal for the
valuation `v ∘ f` of a ring map `f : K → E` into a spherically complete field. If a ring map
`f' : K → E` satisfies `|f'(g) - f(g)| ≤ r |f(g)|` for all `g` and some `r < 1`, then `f'(g)` is
the value of the Taylor map followed by `f` at the displacement `d_i = f'(x_i) - f(x_i)`. -/
theorem IsRingPBasis.hasValueAt_taylorMap_of_close (hx : IsRingPBasis p x) {v : Valuation E ℝ≥0}
    (hsc : IsSphericallyComplete v) (f f' : K →+* E) (hτ : IsOrthonormalPBasis p (v.comap f) x)
    {r : ℝ≥0} (hr : r < 1) (hff' : ∀ g, v (f' g - f g) ≤ r * v (f g)) (g : K) :
    HasValueAt v (fun i => f' (x i) - f (x i)) (hx.taylorMap f g) (f' g) := by
  set d : ι → E := fun i => f' (x i) - f (x i)
  have hx1 : ∀ i, v (f (x i)) = 1 := fun i => by simpa using hτ.2 i
  have hd : ∀ i, v (d i) ≤ r := fun i => by
    have h := hff' (x i)
    rwa [hx1 i, mul_one] at h
  have hz : InOpenUnitPolydisc v d := fun i => (hd i).trans_lt hr
  have hT : ∀ b, IsUnitBounded v (hx.taylorMap f b) := fun b =>
    isUnitBounded_of_le (hx.valuation_coeff_taylorMap_le f hτ b)
  obtain ⟨ψ, hψ⟩ : ∃ ψ : K →+* E, ∀ b, HasValueAt v d (hx.taylorMap f b) (ψ b) :=
    ⟨_, hasValueAt_valueRingHom hsc _ hT hz⟩
  -- `ψ` agrees with `f'` on the `p`-basis.
  have hψx : ∀ i, ψ (x i) = f' (x i) := fun i => by
    have h := HasValueAt.add (hasValueAt_C (w := v) d (f (x i))) (hasValueAt_X (w := v) d i)
    rw [← hx.taylorMap_coord f i] at h
    rw [(hψ (x i)).unique h]
    show f (x i) + (f' (x i) - f (x i)) = f' (x i)
    ring
  have hmon : ∀ e, ψ (taylorMonomial x e) = f' (taylorMonomial x e) := fun e => by
    simp only [taylorMonomial, map_prod, map_pow, hψx]
  have hf'x : ∀ i, v (f' (x i)) ≤ 1 := fun i => by
    have h : f' (x i) = f (x i) + d i := by
      show f' (x i) = f (x i) + (f' (x i) - f (x i))
      ring
    rw [h]
    exact (v.map_add _ _).trans (max_le (hx1 i).le ((hd i).trans hr.le))
  have hmon1 : ∀ e, v (f' (taylorMonomial x e)) ≤ 1 := fun e => by
    simp only [taylorMonomial, map_prod, map_pow]
    exact Finset.prod_le_one₀ (fun _ _ => zero_le) fun i _ => pow_le_one₀ zero_le (hf'x i)
  -- `ψ` is close to `f`, since the Taylor map has constant terms `f`.
  have hψf : ∀ b, v (ψ b - f b) ≤ r * v (f b) := fun b => by
    have h := (hψ b).valuation_sub_constantCoeff_le (hx.valuation_coeff_taylorMap_le f hτ b)
      hr.le hd
    rwa [hx.constantCoeff_taylorMap, mul_comm] at h
  -- The difference `f' - ψ` is bounded by `r^(n + 1) |f|` for every `n`.
  have key : ∀ n b, v (f' b - ψ b) ≤ r ^ (n + 1) * v (f b) := by
    intro n
    induction n with
    | zero =>
      intro b
      rw [zero_add, pow_one, ← sub_sub_sub_cancel_right (f' b) (ψ b) (f b)]
      exact v.map_sub_le (hff' b) (hψf b)
    | succ n ih =>
      intro b
      obtain ⟨c, hc⟩ := mem_frobeniusAdjoin.mp (hx.mem b)
      have hcb : ∀ e, v (f (c e)) ^ p ≤ v (f b) := fun e => by
        have h := hτ.valuation_sum c
        simp only [Valuation.comap_apply] at h
        have h2 : b = ∑ α, c α ^ p * ∏ i, x i ^ (α i : ℕ) := hc
        rw [h2, h]
        exact Finset.le_sup (f := fun α => v (f (c α)) ^ p) (Finset.mem_univ e)
      have hsum : f' b - ψ b =
          ∑ e, (f' (c e) - ψ (c e)) ^ p * f' (taylorMonomial x fun l => (e l : ℕ)) := by
        conv_lhs => rw [hc]
        rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [map_mul, map_mul, map_pow, map_pow, hmon, ← sub_mul, sub_pow_char]
      have hnp : n + 1 + 1 ≤ (n + 1) * p := by nlinarith [hp.out.two_le]
      rw [hsum]
      refine v.map_sum_le fun e _ => ?_
      rw [map_mul, map_pow]
      calc v (f' (c e) - ψ (c e)) ^ p * v (f' (taylorMonomial x fun l => (e l : ℕ)))
          ≤ (r ^ (n + 1) * v (f (c e))) ^ p * 1 :=
            mul_le_mul (pow_le_pow_left₀ zero_le (ih (c e)) p) (hmon1 _) zero_le zero_le
        _ = r ^ ((n + 1) * p) * v (f (c e)) ^ p := by rw [mul_one, mul_pow, pow_mul]
        _ ≤ r ^ (n + 1 + 1) * v (f b) :=
            mul_le_mul (pow_le_pow_of_le_one zero_le hr.le hnp) (hcb e) zero_le zero_le
  -- As `r < 1`, the difference vanishes.
  have hδ : ∀ b, ψ b = f' b := fun b => by
    by_contra hne
    have hpos : 0 < v (f' b - ψ b) :=
      pos_iff_ne_zero.2 fun h => hne (sub_eq_zero.1 (v.zero_iff.1 h)).symm
    have hfb : 0 < v (f b) := by
      refine pos_iff_ne_zero.2 fun h0 => ?_
      have h := key 0 b
      rw [h0, mul_zero] at h
      exact hpos.ne' (le_antisymm h zero_le)
    obtain ⟨n, hn⟩ := NNReal.exists_pow_lt_of_lt_one (div_pos hpos hfb) hr
    rw [lt_div_iff₀ hfb] at hn
    exact lt_irrefl _ ((key n b).trans_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one zero_le hr.le (Nat.le_succ n)) zero_le) hn))
  have h := hψ g
  rwa [hδ g] at h

end Displace

section Subfield

variable {p : ℕ} [Fact p.Prime]

/-- **Taylor maps of a subfield at a displacement.** Let `u` be an orthonormal `p`-basis of a
subfield `K'` of a spherically complete field `P`. If a ring map `f' : K' → P` satisfies
`|f'(g) - g| ≤ r |g|` for all `g` and some `r < 1`, then `f'(g)` is the value of the Taylor map of
`K'` at the displacement `f'(u_i) - u_i`. -/
theorem IsOrthonormalPBasis.hasValueAt_taylorMap_of_close {P : Type*} [Field P] [CharP P p]
    {w : Valuation P ℝ≥0} (hsc : IsSphericallyComplete w) {K' : Subfield P} {j : ℕ}
    {u : Fin j → K'} (hu : IsOrthonormalPBasis p (w.comap K'.subtype) u) (f' : K' →+* P)
    {r : ℝ≥0} (hr : r < 1) (hf' : ∀ g : K', w (f' g - g) ≤ r * w g) (g : K') :
    HasValueAt w (fun i => f' (u i) - u i) (hu.isRingPBasis.taylorMap K'.subtype g) (f' g) :=
  hu.isRingPBasis.hasValueAt_taylorMap_of_close hsc K'.subtype f' hu hr hf' g

end Subfield

end Singularity
