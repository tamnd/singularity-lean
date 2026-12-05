/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3TameClosedField

/-!
# The equation of a step of degree `p`

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box K3 of the proof tree, chain A, third module. It proves Proposition 7.13.21 and Lemma 7.13.22 of Volume 9 of the handbook. In the route C report these are Proposition 1.9 and Lemma 1.10. They come from [Tem3, Proposition 6.1.4].

The fields are subfields of one algebraically closed valued field `Ω` of characteristic `p` with values in `ℝ≥0`. Small values mean near elements. For `a, b ∈ Ω` put `g (T) = T ^ p - a T + b`. In the additive words of the handbook, the conditions on `g` are (C1) `ν (g (c)) < σ` for each `c ∈ K` with supremum `σ`, and (C2) `ν (g (α)) > σ` for some `α ∈ L`. In the multiplicative words of this file, with `s = exp (-σ)`, condition (C1) is `IsCriticalCoset p K a b s`, and condition (C2) is `v (g (α)) < s`.

## Main results

* `Singularity.T3CriticalCoset.exists_dist`: the distance from an element `x ∉ K` that is algebraic over a closed tame-closed field `K` is a positive real number `r`, and it is not attained (Lemma 7.13.13 in the form that the proof of Proposition 7.13.21 uses).
* `Singularity.T3CriticalCoset.exists_truncation`: Steps 1 to 4 of Case 2 of the proof of Proposition 7.13.21. The minimal polynomial of `x`, expanded at a good centre `c ∈ K`, gives `a, b ∈ K` with `a = 0` or `v a = r ^ (p - 1)`, and `v (g (x - c)) < r ^ p`.
* `Singularity.T3CriticalCoset.isCriticalCoset_of_lt`: Steps 5 and 6 of the proof of Proposition 7.13.21. Such an equation satisfies (C1) with `s = r ^ p`.
* `Singularity.T3CriticalCoset.isCriticalCoset_normalize`: Step 7 of the proof of Proposition 7.13.21, the change `T ↦ u T` that makes `a = 1`.
* `Singularity.T3CriticalCoset.exists_isCriticalCoset_of_natDegree_eq` and `exists_isCriticalCoset`: Proposition 7.13.21. For an element `x` of degree `p` over `K`, and for a field `L ⊇ K` with `[L : K] = p`, there are `a ∈ {0, 1}`, `b ∈ K` and `s > 0`, with `s = 1` if `a = 1`, such that (C1) and (C2) hold.
* `Singularity.T3CriticalCoset.exists_artinSchreier_root` and `exists_artinSchreier_root_not_mem`: Lemma 7.13.22. If `v (α ^ p - α + b) < 1` for some `α ∈ L`, then `L` contains a root `β` of `T ^ p - T + b` with `v (α - β) < 1`. If (C1) holds over `K` with `a = 1` and `s = 1`, then `β ∉ K`.

## The proof

For Proposition 7.13.21, let `f` be the minimal polynomial of `x` over `K`, of degree `p`, and let `r = dist(x, K)`. The roots of the derivative `f'` lie in `K`, by Lemma 7.13.14, part 3, so they are farther than `r` from `x`. Put `A₁ = v (f' (x))`. For a centre `c ∈ K` near `x`, `v (f' (c)) = A₁`, and the conjugates of `x - c` all have the value `v (x - c)`, so `A₁ ≤ v (x - c) ^ (p - 1)`. This is Claim A of the handbook: `A₁ ≤ r ^ (p - 1)`. The bound of Lemma 3.52.8 of the handbook (`T3OneVariableBound.valuation_hasseDeriv_eval_mul_le`) for `f'` at `c`, together with `D^(l) f' = (l + 1) D^(l + 1) f` for the Hasse derivatives, gives `v (A_i) μ ^ (i - 1) ≤ A₁` for the coefficients `A_i` of `f (T + c)` and `2 ≤ i ≤ p - 1`. This is Claim B. We choose `t > r` near `r` and a centre `c` with `v (x - c) < t`, and we drop the terms of degree `2` to `p - 1` of `f (T + c)`, and the term of degree `1` if `A₁ < r ^ (p - 1)`. What is left is `g`, and `v (g (x - c)) < r ^ p`.

This argument does not use separability. If `f` is not separable, then `f' = 0`, all the dropped terms are zero, and `a = 0`. So the two cases of the handbook are one case here.

For (C1), the handbook uses a root of `g` near `x - c`. Here we use the identity `g (c') = (c' - α) ^ p - a (c' - α) + g (α)` of characteristic `p`. For `c' ∈ K` the first term has the value `v (c' - α) ^ p > r ^ p`, and the other two terms are smaller.

For Lemma 7.13.22, the product of the values `v (α - β)` over the roots `β` of `T ^ p - T + b` is less than `1`, so some root `β` has `v (α - β) < 1`. If `β ∉ L`, then `β` has a conjugate `β' ≠ β` over `L`, because the polynomial is separable. Then `θ = β' - β` has `θ ^ p = θ`, so `v θ = 1`. But Lemma 7.13.1, part 2 (`T3SplitCriterion.valuation_sub_le_of_isConjRoot`) gives `v θ ≤ v (β - α) < 1`.

## The scope

* In place of a closed field `L` in Lemma 7.13.22, and of the henselian property of `K` in Proposition 7.13.21, the results ask that conjugate elements have the same value (`T3AxSenTate.IsHenselianIn`). For a closed field this holds by `T3ClosurePDegree.isHenselianIn_of_isClosed`.
* The closedness of `K` in the sense of box K1 (`T3QuotedInputs.IsClosedField`) is used only to get a positive distance `r` in `exists_dist`.
* The element `α` of (C2) is `x - c` or `(x - c) / u` with `c, u ∈ K`, so it lies in each field that contains `K` and `x`.
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it, and it does not prove a part of a proof of it.

## References

* The handbook, Volume 9, Section 7.13: Lemma 7.13.1, Lemma 7.13.13, Lemma 7.13.14, Proposition 7.13.21 and Lemma 7.13.22.
* The route C report, Part 1: Proposition 1.9 and Lemma 1.10.
* [Tem3] M. Temkin, Tame distillation and desingularization by p-alterations, Ann. of Math. 186 (2017), arXiv:1508.06255, Proposition 6.1.4.
-/

open scoped NNReal Polynomial Topology

open Polynomial Filter

namespace Singularity

namespace T3CriticalCoset

open T3QuotedInputs T3AxSenTate T3TameClosedField

variable {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0]

/-- **The critical coset** (Volume 9, condition (C1) of Proposition 7.13.21 of the handbook, the special coset `b + S_{a,s}(K)` of [Tem3, Section 6.1]). For `g (T) = T ^ p - a T + b`, each `c ∈ K` has `s < v (g (c))`, and the values `v (g (c))` come arbitrarily near `s`. In the additive words of the handbook, `ν (g (c)) < σ` with supremum `σ`. -/
def IsCriticalCoset (p : ℕ) (K : Subfield Ω) (a b : Ω) (s : ℝ≥0) : Prop :=
  (∀ c ∈ K, s < Valued.v (c ^ p - a * c + b)) ∧
    ∀ s' : ℝ≥0, s < s' → ∃ c ∈ K, Valued.v (c ^ p - a * c + b) < s'

/-- **A condition near `r` holds above `r`.** If a property holds for all `t` near `r`, then it holds for some `t > r`. -/
theorem exists_gt_of_eventually {r : ℝ≥0} {P : ℝ≥0 → Prop} (h : ∀ᶠ t in 𝓝 r, P t) :
    ∃ t, r < t ∧ P t := by
  obtain ⟨t, ht, htr⟩ :=
    ((h.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin : Set.Ioi r ∈ 𝓝[>] r)).exists
  exact ⟨t, htr, ht⟩

/-- **The distance to a closed tame-closed field** (Volume 9, Lemma 7.13.13 of the handbook, in the form that the proof of Proposition 7.13.21 uses). Let `K` be tame-closed and closed in the sense of box K1, and let `x ∉ K` be algebraic over `K`. Then the distance `r = dist(x, K)` is positive, `r < v (x - c)` for each `c ∈ K`, and the values `v (x - c)` come arbitrarily near `r`. -/
theorem exists_dist {K : Subfield Ω}
    (hK : IsTameClosed (Valued.v : Valuation Ω ℝ≥0).valuationSubring K)
    (hKc : IsClosedField (Valued.v : Valuation Ω ℝ≥0).valuationSubring K) {x : Ω}
    (hx : IsAlgebraic K x) (hxK : x ∉ K) :
    ∃ r : ℝ≥0, 0 < r ∧ (∀ c ∈ K, r < Valued.v (x - c)) ∧
      ∀ t : ℝ≥0, r < t → ∃ c ∈ K, Valued.v (x - c) < t := by
  have he := Valuation.isEquiv_valuation_valuationSubring (Valued.v : Valuation Ω ℝ≥0)
  set r := ⨅ c : K, Valued.v (x - c) with hrdef
  have hle : ∀ c ∈ K, r ≤ Valued.v (x - c) := fun c hc =>
    ciInf_le' (fun c : K => Valued.v (x - c)) ⟨c, hc⟩
  have hinf : ∀ t : ℝ≥0, r < t → ∃ c ∈ K, Valued.v (x - c) < t := fun t ht => by
    obtain ⟨c, hc⟩ := exists_lt_of_ciInf_lt ht
    exact ⟨c, c.2, hc⟩
  have hr0 : 0 < r := by
    by_contra h0
    rw [not_lt, nonpos_iff_eq_zero] at h0
    refine hxK (hKc x fun z hz => ?_)
    have hz' : r < Valued.v z := by
      rw [h0]
      exact zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hz)
    obtain ⟨c, hc, hlt⟩ := hinf _ hz'
    exact ⟨c, hc, he.lt_iff_lt.1 hlt⟩
  refine ⟨r, hr0, fun c hc => lt_of_le_of_ne (hle c hc) fun heq => ?_, hinf⟩
  have hxc : x - c ≠ 0 := fun h => hxK (by rwa [sub_eq_zero.1 h])
  have halg : IsAlgebraic K (x - c) :=
    (hx.isIntegral.sub (isIntegral_algebraMap (x := (⟨c, hc⟩ : K)))).isAlgebraic
  obtain ⟨c', hc', hlt⟩ := isTameClosed_iff.1 hK _ halg hxc
  rw [sub_sub, ← heq] at hlt
  exact (not_le.2 hlt) (hle _ (add_mem hc hc'))

/-- **The value of a polynomial at a near point.** Let `G` be a polynomial over `Ω`. If `v (y - z) < v (y - γ)` for each root `γ` of `G`, then `v (G (z)) = v (G (y))`. -/
theorem valuation_eval_eq_of_lt [IsAlgClosed Ω] (G : Polynomial Ω) {y z : Ω}
    (h : ∀ γ ∈ G.roots, Valued.v (y - z) < Valued.v (y - γ)) :
    Valued.v (G.eval z) = Valued.v (G.eval y) := by
  have hs := IsAlgClosed.splits G
  rw [hs.eval_eq_prod_roots, hs.eval_eq_prod_roots, map_mul, map_mul, map_multiset_prod,
    map_multiset_prod, Multiset.map_map, Multiset.map_map]
  congr 2
  refine Multiset.map_congr rfl fun γ hγ => ?_
  have h1 : z - γ = (y - γ) - (y - z) := by ring
  simp only [Function.comp_apply]
  rw [h1, Valuation.map_sub_eq_of_lt_left _ (h γ hγ)]

variable (p : ℕ) [hp : Fact p.Prime] [CharP Ω p]

/-- **The equation of degree `p` near an element** (Volume 9, (C1) in Steps 5 and 6 of the proof of Proposition 7.13.21 of the handbook). Let `r > 0` with `r < v (α - c)` for each `c ∈ K`, and with values `v (α - c)` arbitrarily near `r`. Let `a = 0` or `v a = r ^ (p - 1)`, and let `g (T) = T ^ p - a T + b` with `v (g (α)) < r ^ p`. Then `g` satisfies (C1) with `s = r ^ p`.

The proof uses `g (c) = (c - α) ^ p - a (c - α) + g (α)`, so `v (g (c)) = v (α - c) ^ p`. -/
theorem isCriticalCoset_of_lt {K : Subfield Ω} {a b α : Ω} {r : ℝ≥0} (hr0 : 0 < r)
    (ha : a = 0 ∨ Valued.v a = r ^ (p - 1)) (hr : ∀ c ∈ K, r < Valued.v (α - c))
    (hinf : ∀ t : ℝ≥0, r < t → ∃ c ∈ K, Valued.v (α - c) < t)
    (hg : Valued.v (α ^ p - a * α + b) < r ^ p) : IsCriticalCoset p K a b (r ^ p) := by
  have hp1 : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hp.out.one_lt
  have hval : ∀ c ∈ K, Valued.v (c ^ p - a * c + b) = Valued.v (α - c) ^ p := by
    intro c hc
    set d := c - α with hd
    have hvd : Valued.v d = Valued.v (α - c) := by rw [hd, Valuation.map_sub_swap]
    have hrd : r < Valued.v d := hvd ▸ hr c hc
    have hid : c ^ p - a * c + b = (d ^ p - a * d) + (α ^ p - a * α + b) := by
      rw [hd, sub_pow_char]
      ring
    have h1 : Valued.v (a * d) < Valued.v (d ^ p) := by
      rw [map_pow]
      rcases ha with rfl | ha
      · rw [zero_mul, map_zero]
        exact pow_pos (hr0.trans hrd) p
      · rw [map_mul, ha]
        have h2 : r ^ (p - 1) < Valued.v d ^ (p - 1) := pow_lt_pow_left₀ hrd zero_le hp1
        calc r ^ (p - 1) * Valued.v d < Valued.v d ^ (p - 1) * Valued.v d :=
              mul_lt_mul_of_pos_right h2 (hr0.trans hrd)
          _ = Valued.v d ^ p := by rw [← pow_succ, Nat.sub_add_cancel hp.out.one_lt.le]
    have h3 : Valued.v (d ^ p - a * d) = Valued.v d ^ p := by
      rw [Valuation.map_sub_eq_of_lt_left _ h1, map_pow]
    have h4 : Valued.v (α ^ p - a * α + b) < Valued.v (d ^ p - a * d) := by
      rw [h3]
      exact hg.trans (pow_lt_pow_left₀ hrd zero_le hp.out.ne_zero)
    rw [hid, Valuation.map_add_eq_of_lt_left _ h4, h3, hvd]
  refine ⟨fun c hc => ?_, fun s' hs' => ?_⟩
  · rw [hval c hc]
    exact pow_lt_pow_left₀ (hr c hc) zero_le hp.out.ne_zero
  · have hev : ∀ᶠ t in 𝓝 r, t ^ p < s' :=
      (continuous_pow p).continuousAt.eventually_lt continuousAt_const hs'
    obtain ⟨t, hrt, hts⟩ := exists_gt_of_eventually hev
    obtain ⟨c, hc, hct⟩ := hinf t hrt
    refine ⟨c, hc, ?_⟩
    rw [hval c hc]
    exact (pow_lt_pow_left₀ hct zero_le hp.out.ne_zero).trans hts

omit [Valued Ω ℝ≥0] hp [CharP Ω p] in
/-- **The change of variable `T ↦ u T`** (Volume 9, Step 7 of the proof of Proposition 7.13.21 of the handbook, the identity). If `u ≠ 0` and `a u = u ^ p`, then `g (u c) = u ^ p g₁ (c)` for `g (T) = T ^ p - a T + b` and `g₁ (T) = T ^ p - T + b / u ^ p`. -/
theorem normalize_eq {a b u : Ω} (hu0 : u ≠ 0) (hau : a * u = u ^ p) (c : Ω) :
    (u * c) ^ p - a * (u * c) + b = u ^ p * (c ^ p - 1 * c + b / u ^ p) := by
  have h : a * (u * c) = u ^ p * c := by rw [← hau]; ring
  rw [mul_add, mul_sub, mul_div_cancel₀ _ (pow_ne_zero _ hu0), mul_pow, h]
  ring

omit hp [CharP Ω p] in
/-- **The change of variable keeps (C1)** (Volume 9, Step 7 of the proof of Proposition 7.13.21 of the handbook). Let `u ∈ K` with `u ≠ 0` and `a u = u ^ p`. If `T ^ p - a T + b` satisfies (C1) over `K` with the bound `s`, then `T ^ p - T + b / u ^ p` satisfies (C1) with the bound `s / v u ^ p`. -/
theorem isCriticalCoset_normalize {K : Subfield Ω} {a b u : Ω} {s : ℝ≥0} (hu : u ∈ K)
    (hu0 : u ≠ 0) (hau : a * u = u ^ p) (h : IsCriticalCoset p K a b s) :
    IsCriticalCoset p K 1 (b / u ^ p) (s / Valued.v u ^ p) := by
  have hvu : 0 < Valued.v u ^ p :=
    pow_pos (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hu0)) p
  have hval : ∀ c : Ω, Valued.v ((u * c) ^ p - a * (u * c) + b) =
      Valued.v u ^ p * Valued.v (c ^ p - 1 * c + b / u ^ p) := fun c => by
    rw [normalize_eq p hu0 hau c, map_mul, map_pow]
  refine ⟨fun c hc => ?_, fun s' hs' => ?_⟩
  · have h1 := h.1 (u * c) (mul_mem hu hc)
    rw [hval c] at h1
    rw [div_lt_iff₀ hvu, mul_comm]
    exact h1
  · have hs'' : s < s' * Valued.v u ^ p := by rwa [← div_lt_iff₀ hvu]
    obtain ⟨c₀, hc₀, hlt⟩ := h.2 _ hs''
    refine ⟨c₀ / u, div_mem hc₀ hu, ?_⟩
    have h1 := hval (c₀ / u)
    rw [mul_div_cancel₀ _ hu0] at h1
    rw [h1, mul_comm] at hlt
    exact lt_of_mul_lt_mul_right hlt zero_le

omit hp [CharP Ω p] in
/-- **The change of variable keeps (C2)** (Volume 9, Step 7 of the proof of Proposition 7.13.21 of the handbook). If `u ≠ 0` and `a u = u ^ p`, then `v (g₁ (α / u)) = v (g (α)) / v u ^ p`. -/
theorem valuation_normalize {a b u : Ω} (hu0 : u ≠ 0) (hau : a * u = u ^ p) (α : Ω) :
    Valued.v ((α / u) ^ p - 1 * (α / u) + b / u ^ p) =
      Valued.v (α ^ p - a * α + b) / Valued.v u ^ p := by
  have hvu : Valued.v u ^ p ≠ 0 :=
    pow_ne_zero _ ((Valuation.ne_zero_iff _).2 hu0)
  have h := normalize_eq p (b := b) hu0 hau (α / u)
  rw [mul_div_cancel₀ _ hu0] at h
  rw [h, map_mul, map_pow, mul_div_cancel_left₀ _ hvu]

variable [IsAlgClosed Ω]

omit [Valued Ω ℝ≥0] [IsAlgClosed Ω] in
/-- **The derivative and the Hasse derivatives.** The `l`-th Hasse derivative of `F'` is `(l + 1)` times the `(l + 1)`-th Hasse derivative of `F`. -/
theorem hasseDeriv_derivative_eval (F : Polynomial Ω) (l : ℕ) (c : Ω) :
    (hasseDeriv l (derivative F)).eval c = ((l + 1 : ℕ) : Ω) * (hasseDeriv (l + 1) F).eval c := by
  have h := congrArg (fun φ => φ F) (hasseDeriv_comp (R := Ω) l 1)
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.smul_apply, hasseDeriv_one'] at h
  rw [h, Nat.choose_succ_self_right, eval_smul, nsmul_eq_mul]

variable {p}

/-- **The truncation** (Volume 9, Steps 1 to 4 of Case 2 of the proof of Proposition 7.13.21 of the handbook, and Claims A and B there). Let `K` be tame-closed, with conjugates of the same value, and let `x` be integral over `K` of degree `p`. Let `r > 0` with `r < v (x - c)` for each `c ∈ K`, and with values `v (x - c)` arbitrarily near `r`. Then there are `a, b, c ∈ K` with `a = 0` or `v a = r ^ (p - 1)`, such that `v (g (x - c)) < r ^ p` for `g (T) = T ^ p - a T + b`.

The coefficients `a` and `b` come from the expansion `f (T + c)` of the minimal polynomial `f` of `x`. The proof does not use that `f` is separable. -/
theorem exists_truncation {K : Subfield Ω}
    (hK : IsTameClosed (Valued.v : Valuation Ω ℝ≥0).valuationSubring K)
    (hH : T3AxSenTate.IsHenselianIn K) {x : Ω} (hx : IsIntegral K x)
    (hdeg : (minpoly K x).natDegree = p) {r : ℝ≥0} (hr0 : 0 < r)
    (hr : ∀ c ∈ K, r < Valued.v (x - c))
    (hinf : ∀ t : ℝ≥0, r < t → ∃ c ∈ K, Valued.v (x - c) < t) :
    ∃ a ∈ K, (a = 0 ∨ Valued.v a = r ^ (p - 1)) ∧ ∃ b ∈ K, ∃ c ∈ K,
      Valued.v ((x - c) ^ p - a * (x - c) + b) < r ^ p := by
  classical
  have hp1 : 1 < p := hp.out.one_lt
  set f := minpoly K x with hf
  set F := f.map (algebraMap K Ω) with hF
  have hFm : F.Monic := (minpoly.monic hx).map _
  have hFdeg : F.natDegree = p := by rw [hF, natDegree_map, hdeg]
  set F' := derivative F with hF'
  -- The roots of `F'` lie in `K`, so they are farther than `r` from `x`.
  have hrootK : ∀ γ ∈ F'.roots, γ ∈ K := by
    intro γ hγ
    have hγ' := (mem_roots'.1 hγ)
    have hd0 : derivative f ≠ 0 := by
      intro h0
      apply hγ'.1
      rw [hF', hF, derivative_map, h0, Polynomial.map_zero]
    have hdl : (derivative f).natDegree < p := by
      rw [← hdeg]
      exact natDegree_derivative_lt (by rw [hdeg]; exact hp.out.ne_zero)
    refine mem_of_aeval_eq_zero_of_natDegree_lt hK hH hd0 hdl ?_
    have h2 := hγ'.2
    rw [IsRoot, hF', hF, derivative_map, eval_map] at h2
    rw [aeval_def]
    exact h2
  have hroot : ∀ γ ∈ F'.roots, r < Valued.v (x - γ) := fun γ hγ => hr γ (hrootK γ hγ)
  -- The coefficients of `F (T + c)` lie in `K`.
  have hcoeff : ∀ c ∈ K, ∀ i, (taylor c F).coeff i ∈ K := by
    intro c hc i
    have h : taylor c F = (taylor (⟨c, hc⟩ : K) f).map (algebraMap K Ω) := by
      rw [map_taylor]
      rfl
    rw [h, coeff_map]
    exact SetLike.coe_mem _
  set A₁ := Valued.v (F'.eval x) with hA₁
  -- Near centres give the same value of `F'`.
  have hA₁c : ∀ c : Ω, (∀ γ ∈ F'.roots, Valued.v (x - c) < Valued.v (x - γ)) →
      Valued.v (F'.eval c) = A₁ := fun c h => valuation_eval_eq_of_lt F' h
  -- Claim A at one centre.
  have hclaimA : ∀ c ∈ K, Valued.v (F'.eval c) ≤ Valued.v (x - c) ^ (p - 1) := by
    intro c hc
    set τ := Valued.v (x - c) with hτ
    have hτ0 : 0 < τ := hr0.trans (hr c hc)
    have hroots : ∀ a ∈ F.roots, Valued.v (c - a) = τ := by
      intro a ha
      have ha' : aeval a f = 0 := by
        have h2 := (mem_roots'.1 ha).2
        rw [IsRoot, hF, eval_map] at h2
        rw [aeval_def]
        exact h2
      have hconj : IsConjRoot K (x - algebraMap K Ω ⟨c, hc⟩) (a - algebraMap K Ω ⟨c, hc⟩) :=
        (isConjRoot_of_aeval_eq_zero hx ha').sub_algebraMap _
      have hint : IsIntegral K (x - algebraMap K Ω ⟨c, hc⟩) := hx.sub isIntegral_algebraMap
      have h3 := hH _ _ hint hconj
      rw [Valuation.map_sub_swap]
      exact h3
    have hbound := T3OneVariableBound.valuation_coeff_taylor_mul_le (w := Valued.v)
      (ε := τ) (f := F) (ζ := c) (fun a ha => (hroots a ha).ge) 1
    have hspl := IsAlgClosed.splits F
    have hcard : Multiset.card F.roots = p := by
      rw [← hFdeg, ← splits_iff_card_roots.1 hspl]
    have heval : Valued.v (F.eval c) = τ ^ p := by
      rw [hspl.eval_eq_prod_roots_of_monic hFm, map_multiset_prod, Multiset.map_map,
        Multiset.map_congr (f := ⇑Valued.v ∘ fun x => c - x) (g := fun _ => τ) rfl
          fun a ha => hroots a ha, Multiset.map_const', Multiset.prod_replicate,
        hcard]
    rw [taylor_coeff_one, heval, pow_one] at hbound
    rw [← Nat.sub_add_cancel hp1.le, pow_succ] at hbound
    rw [← hF'] at hbound
    exact le_of_mul_le_mul_right hbound hτ0
  -- Claim A: `A₁ ≤ r ^ (p - 1)`.
  have hA₁r : A₁ ≤ r ^ (p - 1) := by
    by_contra hlt
    rw [not_le] at hlt
    have hev1 : ∀ᶠ t in 𝓝 r, t ^ (p - 1) < A₁ :=
      (continuous_pow (p - 1)).continuousAt.eventually_lt continuousAt_const hlt
    have hev2 : ∀ᶠ t in 𝓝 r, ∀ γ ∈ F'.roots.toFinset, t < Valued.v (x - γ) :=
      (eventually_all_finset _).2 fun γ hγ =>
        continuousAt_id.eventually_lt continuousAt_const (hroot γ (Multiset.mem_toFinset.1 hγ))
    obtain ⟨t, hrt, ht1, ht2⟩ := exists_gt_of_eventually (hev1.and hev2)
    obtain ⟨c, hc, hct⟩ := hinf t hrt
    have h1 := hA₁c c fun γ hγ => hct.trans (ht2 γ (Multiset.mem_toFinset.2 hγ))
    have h2 := hclaimA c hc
    rw [h1] at h2
    exact (not_lt.2 (h2.trans (pow_le_pow_left₀ zero_le hct.le _))) ht1
  -- The choice of `t`.
  have hev1 : ∀ᶠ t in 𝓝 r, ∀ γ ∈ F'.roots.toFinset, t ^ 2 < r * Valued.v (x - γ) :=
    (eventually_all_finset _).2 fun γ hγ =>
      (continuous_pow 2).continuousAt.eventually_lt continuousAt_const (by
        rw [pow_two]
        exact mul_lt_mul_of_pos_left (hroot γ (Multiset.mem_toFinset.1 hγ)) hr0)
  have hev2 : ∀ᶠ t in 𝓝 r, A₁ < r ^ (p - 1) → A₁ * t < r ^ p := by
    by_cases h : A₁ < r ^ (p - 1)
    · have h' : A₁ * r < r ^ p := by
        rw [← Nat.sub_add_cancel hp1.le, pow_succ]
        exact mul_lt_mul_of_pos_right h hr0
      filter_upwards [(continuousAt_const.mul continuousAt_id).eventually_lt continuousAt_const h']
        with t ht using fun _ => ht
    · exact Eventually.of_forall fun t h' => absurd h' h
  obtain ⟨t, hrt, ht1, ht2⟩ := exists_gt_of_eventually (hev1.and hev2)
  have ht0 : 0 < t := hr0.trans hrt
  set μ := t ^ 2 / r with hμ
  have hrμ : r * μ = t ^ 2 := mul_div_cancel₀ _ hr0.ne'
  have htμ : t ≤ μ := by
    rw [hμ, le_div_iff₀ hr0, pow_two]
    exact mul_le_mul_of_nonneg_left hrt.le zero_le
  have hμγ : ∀ γ ∈ F'.roots, μ < Valued.v (x - γ) := fun γ hγ => by
    rw [hμ, div_lt_iff₀ hr0, mul_comm]
    exact ht1 γ (Multiset.mem_toFinset.2 hγ)
  have htγ : ∀ γ ∈ F'.roots, t < Valued.v (x - γ) := fun γ hγ => htμ.trans_lt (hμγ γ hγ)
  obtain ⟨c, hc, hct⟩ := hinf t hrt
  set y := x - c with hy
  set A : ℕ → Ω := fun i => (taylor c F).coeff i with hA
  have hvA₁ : Valued.v (A 1) = A₁ := by
    rw [hA]
    simp only
    rw [taylor_coeff_one, ← hF']
    exact hA₁c c fun γ hγ => hct.trans (htγ γ hγ)
  -- Claim B: `v (A (l + 2)) μ ^ (l + 1) ≤ A₁` for `l + 2 < p`.
  have hclaimB : ∀ l, l + 2 < p → Valued.v (A (l + 2)) * μ ^ (l + 1) ≤ A₁ := by
    intro l hl
    have hε : ∀ γ ∈ F'.roots, μ ≤ Valued.v (c - γ) := by
      intro γ hγ
      have h1 : c - γ = (x - γ) - (x - c) := by ring
      rw [h1, Valuation.map_sub_eq_of_lt_left _ (hct.trans (htγ γ hγ))]
      exact (hμγ γ hγ).le
    have hb := T3OneVariableBound.valuation_hasseDeriv_eval_mul_le
      (w := Valued.v) (ε := μ) hε (l + 1)
    rw [hF', hasseDeriv_derivative_eval, map_mul,
      T3TameClosedField.valuation_natCast_eq_one p (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) (by omega)), one_mul,
      ← hF', hA₁c c fun γ hγ => hct.trans (htγ γ hγ)] at hb
    rw [hA]
    simp only
    rw [taylor_coeff]
    exact hb
  have hvy : Valued.v y < t := hct
  have hrp0 : r ^ p ≠ 0 := pow_ne_zero _ hr0.ne'
  -- The terms of degree `2` to `p - 1` are small.
  have hterm : ∀ l, l + 2 < p → Valued.v (A (l + 2) * y ^ (l + 2)) < r ^ p := by
    intro l hl
    rw [map_mul, map_pow]
    rcases eq_or_ne (Valued.v (A (l + 2))) 0 with h0 | h0
    · rw [h0, zero_mul]
      exact pow_pos hr0 p
    have h1 : Valued.v y ^ (l + 2) < t ^ (l + 2) := pow_lt_pow_left₀ hvy zero_le (by omega)
    have h2 : t ^ (l + 2) ≤ r * μ ^ (l + 1) := by
      rw [pow_add, mul_comm, ← hrμ, pow_succ, mul_assoc, mul_comm μ]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le htμ l) zero_le) zero_le
    calc Valued.v (A (l + 2)) * Valued.v y ^ (l + 2)
        < Valued.v (A (l + 2)) * t ^ (l + 2) := mul_lt_mul_of_pos_left h1 (zero_lt_iff.2 h0)
      _ ≤ Valued.v (A (l + 2)) * (r * μ ^ (l + 1)) := mul_le_mul_of_nonneg_left h2 zero_le
      _ = r * (Valued.v (A (l + 2)) * μ ^ (l + 1)) := by ring
      _ ≤ r * r ^ (p - 1) := mul_le_mul_of_nonneg_left ((hclaimB l hl).trans hA₁r) zero_le
      _ = r ^ p := by rw [← pow_succ', Nat.sub_add_cancel hp1.le]
  -- The expansion of `0 = F (x)` at `c`.
  obtain ⟨q, hq⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
  set S := ∑ i ∈ Finset.range q, A (i + 2) * y ^ (i + 2) with hS
  have hSv : Valued.v S < r ^ p :=
    Valuation.map_sum_lt _ hrp0 fun i hi => hterm i (by rw [Finset.mem_range] at hi; omega)
  have hexp : y ^ p + S + A 1 * y + A 0 = 0 := by
    have h0 : (taylor c F).eval y = 0 := by
      rw [taylor_eval, hy, sub_add_cancel, hF, eval_map, ← aeval_def]
      exact minpoly.aeval K x
    have hnd : (taylor c F).natDegree < q + 2 + 1 := by
      rw [natDegree_taylor, hFdeg, hq]
      omega
    rw [eval_eq_sum_range' hnd, Finset.sum_range_succ, Finset.sum_range_succ',
      Finset.sum_range_succ'] at h0
    have hlead : (taylor c F).coeff (q + 2) = 1 := by
      rw [← hq, ← hFdeg, ← natDegree_taylor F c, coeff_natDegree, leadingCoeff_taylor,
        hFm.leadingCoeff]
    rw [hlead, one_mul, pow_zero, mul_one, pow_one] at h0
    rw [hq, hS, hA]
    simp only
    rw [← h0]
    ring
  by_cases hcase : A₁ < r ^ (p - 1)
  · -- The case `a = 0`: drop also the term of degree `1`.
    refine ⟨0, zero_mem K, Or.inl rfl, A 0, hcoeff c hc 0, c, hc, ?_⟩
    have h1 : Valued.v (A 1 * y) < r ^ p := by
      rw [map_mul, hvA₁]
      exact (mul_le_mul_of_nonneg_left hvy.le zero_le).trans_lt (ht2 hcase)
    have h2 : y ^ p - 0 * y + A 0 = -(S + A 1 * y) := by
      linear_combination hexp
    rw [h2, Valuation.map_neg]
    exact Valuation.map_add_lt _ hSv h1
  · -- The case `v a = r ^ (p - 1)`: keep the term of degree `1`.
    have heq : A₁ = r ^ (p - 1) := le_antisymm hA₁r (not_lt.1 hcase)
    refine ⟨-A 1, neg_mem (hcoeff c hc 1), Or.inr (by rw [Valuation.map_neg, hvA₁, heq]),
      A 0, hcoeff c hc 0, c, hc, ?_⟩
    have h2 : y ^ p - -A 1 * y + A 0 = -S := by
      linear_combination hexp
    rw [h2, Valuation.map_neg]
    exact hSv

/-- **The equation of an element of degree `p`** (Volume 9, Proposition 7.13.21 of the handbook, and Proposition 1.9 of the route C report, for one element). Let `K` be tame-closed and closed in the sense of box K1, with conjugates of the same value. Let `x` be integral over `K` of degree `p`. Then there are `a ∈ {0, 1}`, `b ∈ K` and `s > 0`, with `s = 1` if `a = 1`, such that `g (T) = T ^ p - a T + b` satisfies (C1) over `K` with the bound `s`. Also some `α` in each field that contains `K` and `x` has `v (g (α)) < s`. This is (C2). -/
theorem exists_isCriticalCoset_of_natDegree_eq {K : Subfield Ω}
    (hK : IsTameClosed (Valued.v : Valuation Ω ℝ≥0).valuationSubring K)
    (hKc : IsClosedField (Valued.v : Valuation Ω ℝ≥0).valuationSubring K)
    (hH : T3AxSenTate.IsHenselianIn K) {x : Ω} (hx : IsIntegral K x)
    (hdeg : (minpoly K x).natDegree = p) :
    ∃ a : Ω, (a = 0 ∨ a = 1) ∧ ∃ b ∈ K, ∃ s : ℝ≥0, 0 < s ∧ (a = 1 → s = 1) ∧
      IsCriticalCoset p K a b s ∧ ∃ α : Ω, (∀ L : Subfield Ω, K ≤ L → x ∈ L → α ∈ L) ∧
        Valued.v (α ^ p - a * α + b) < s := by
  have hp1 : 1 < p := hp.out.one_lt
  have hxK : x ∉ K := by
    intro hxK
    have h := (minpoly.natDegree_eq_one_iff (A := K) (B := Ω) (x := x)).2 (RingHom.mem_range.2 ⟨(⟨x, hxK⟩ : K), rfl⟩)
    rw [hdeg] at h
    exact hp1.ne' h
  obtain ⟨r, hr0, hr, hinf⟩ := exists_dist hK hKc hx.isAlgebraic hxK
  obtain ⟨a, haK, ha, b, hb, c, hc, hg⟩ := exists_truncation hK hH hx hdeg hr0 hr hinf
  have hαr : ∀ c' ∈ K, r < Valued.v (x - c - c') := fun c' hc' => by
    rw [sub_sub]
    exact hr _ (add_mem hc hc')
  have hαinf : ∀ t : ℝ≥0, r < t → ∃ c' ∈ K, Valued.v (x - c - c') < t := fun t ht => by
    obtain ⟨c'', hc'', hlt⟩ := hinf t ht
    refine ⟨c'' - c, sub_mem hc'' hc, ?_⟩
    rwa [sub_sub, add_sub_cancel]
  have hcos := isCriticalCoset_of_lt p hr0 ha hαr hαinf hg
  have hαL : ∀ L : Subfield Ω, K ≤ L → x ∈ L → x - c ∈ L := fun L hKL hxL =>
    sub_mem hxL (hKL hc)
  rcases ha with rfl | ha
  · exact ⟨0, Or.inl rfl, b, hb, r ^ p, pow_pos hr0 p, fun h => absurd h zero_ne_one, hcos,
      x - c, hαL, hg⟩
  -- The case `v a = r ^ (p - 1)`: the change of variable `T ↦ u T` with `u ^ (p - 1) = a`.
  have hp1' : 0 < p - 1 := Nat.sub_pos_of_lt hp1
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq a hp1'
  have huK : u ∈ K := by
    refine mem_of_aeval_eq_zero_of_natDegree_lt hK hH
      (X_pow_sub_C_ne_zero hp1' (⟨a, haK⟩ : K)) (by rw [natDegree_X_pow_sub_C]; omega) ?_
    simp only [map_sub, map_pow, aeval_X, aeval_C]
    rw [hu, sub_eq_zero]
    rfl
  have hvu : Valued.v u = r := by
    have h : Valued.v u ^ (p - 1) = r ^ (p - 1) := by rw [← map_pow, hu, ha]
    exact (pow_left_inj₀ zero_le zero_le hp1'.ne').1 h
  have hu0 : u ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hvu
    exact hr0.ne' hvu.symm
  have hau : a * u = u ^ p := by
    rw [← hu, ← pow_succ, Nat.sub_add_cancel hp1.le]
  have hcos' := isCriticalCoset_normalize p huK hu0 hau hcos
  have hs : r ^ p / Valued.v u ^ p = 1 := by
    rw [hvu]
    exact div_self (pow_ne_zero _ hr0.ne')
  rw [hs] at hcos'
  refine ⟨1, Or.inr rfl, b / u ^ p, div_mem hb (pow_mem huK p), 1, one_pos, fun _ => rfl, hcos',
    (x - c) / u, fun L hKL hxL => div_mem (hαL L hKL hxL) (hKL huK), ?_⟩
  rw [valuation_normalize p hu0 hau, hvu, div_lt_one (pow_pos hr0 p)]
  exact hg

/-- **The equation of a step of degree `p`** (Volume 9, Proposition 7.13.21 of the handbook, Proposition 1.9 of the route C report, and [Tem3, Proposition 6.1.4]). Let `K` be tame-closed and closed in the sense of box K1, with conjugates of the same value. Let `L ⊇ K` with `[L : K] = p`. Then there are `a ∈ {0, 1}`, `b ∈ K` and `s > 0`, with `s = 1` if `a = 1`, such that `g (T) = T ^ p - a T + b` satisfies (C1) over `K` with the bound `s`, and some `α ∈ L` has `v (g (α)) < s`, which is (C2). -/
theorem exists_isCriticalCoset {K L : Subfield Ω}
    (hK : IsTameClosed (Valued.v : Valuation Ω ℝ≥0).valuationSubring K)
    (hKc : IsClosedField (Valued.v : Valuation Ω ℝ≥0).valuationSubring K)
    (hH : T3AxSenTate.IsHenselianIn K) (hKL : K ≤ L) (hL : Subfield.relfinrank K L = p) :
    ∃ a : Ω, (a = 0 ∨ a = 1) ∧ ∃ b ∈ K, ∃ s : ℝ≥0, 0 < s ∧ (a = 1 → s = 1) ∧
      IsCriticalCoset p K a b s ∧ ∃ α ∈ L, Valued.v (α ^ p - a * α + b) < s := by
  have hp1 : 1 < p := hp.out.one_lt
  have hLK : ¬ L ≤ K := by
    intro h
    rw [Subfield.relfinrank_eq_one_iff.2 h] at hL
    exact hp1.ne hL
  obtain ⟨x, hxL, hxK⟩ := IsConcreteLE.not_le_iff_exists.1 hLK
  have hfin : FiniteDimensional K (Subfield.extendScalars hKL) := by
    rw [Subfield.relfinrank_eq_finrank_of_le hKL] at hL
    exact Module.finite_of_finrank_pos (by rw [hL]; exact hp.out.pos)
  have hx : IsIntegral K x :=
    (IsIntegral.of_finite K (⟨x, hxL⟩ : Subfield.extendScalars hKL)).map
      (IntermediateField.val _)
  set E := (IntermediateField.adjoin K {x}).toSubfield with hE
  have hKE : K ≤ E := fun z hz => (IntermediateField.adjoin K {x}).algebraMap_mem ⟨z, hz⟩
  have hEL : E ≤ L := fun z hz =>
    (IntermediateField.adjoin_simple_le_iff.2 (show x ∈ Subfield.extendScalars hKL from hxL)) hz
  have hEdeg : Subfield.relfinrank K E = (minpoly K x).natDegree := by
    have h : Subfield.extendScalars hKE = IntermediateField.adjoin K {x} :=
      IntermediateField.ext fun _ => Iff.rfl
    rw [Subfield.relfinrank_eq_finrank_of_le hKE, h, IntermediateField.adjoin.finrank hx]
  have hdvd : (minpoly K x).natDegree ∣ p := by
    rw [← hEdeg, ← hL, ← Subfield.relfinrank_mul_relfinrank hKE hEL]
    exact dvd_mul_right _ _
  have hdeg : (minpoly K x).natDegree = p := by
    rcases (Nat.dvd_prime hp.out).1 hdvd with h | h
    · exact absurd ((minpoly.natDegree_eq_one_iff (A := K) (B := Ω) (x := x)).1 h) fun ⟨z, hz⟩ => hxK (hz ▸ z.2)
    · exact h
  obtain ⟨a, ha, b, hb, s, hs, has, hcos, α, hαL, hα⟩ :=
    exists_isCriticalCoset_of_natDegree_eq hK hKc hH hx hdeg
  exact ⟨a, ha, b, hb, s, hs, has, hcos, α, hαL L hKL hxL, hα⟩

/-- **The Artin-Schreier root** (Volume 9, Lemma 7.13.22 of the handbook, Lemma 1.10 of the route C report, and [Tem3, Proposition 6.1.4(iii)]). Let conjugate elements over `L` have the same value, let `b ∈ L`, and let `α ∈ L` with `v (α ^ p - α + b) < 1`. Then `L` contains a root `β` of `T ^ p - T + b` with `v (α - β) < 1`.

This is a case of Krasner's lemma. The proof uses Lemma 7.13.1, part 2 (`T3SplitCriterion.valuation_sub_le_of_isConjRoot`) in its place. -/
theorem exists_artinSchreier_root {L : Subfield Ω} (hH : T3AxSenTate.IsHenselianIn L) {b : Ω}
    (hb : b ∈ L) {α : Ω} (hα : α ∈ L) (hg : Valued.v (α ^ p - α + b) < 1) :
    ∃ β ∈ L, β ^ p - β + b = 0 ∧ Valued.v (α - β) < 1 := by
  have hp1 : 1 < p := hp.out.one_lt
  set G : Polynomial Ω := X ^ p - (X - C b) with hG
  have hdeg : (X - C b).degree < (X ^ p : Polynomial Ω).degree := by
    rw [degree_X_sub_C, degree_X_pow]
    exact_mod_cast hp1
  have hGm : G.Monic := (monic_X_pow p).sub_of_left hdeg
  have hGe : ∀ y : Ω, G.eval y = y ^ p - y + b := fun y => by
    rw [hG]
    simp only [eval_sub, eval_pow, eval_X, eval_C]
    ring
  -- Some root of `G` is near `α`.
  have hspl := IsAlgClosed.splits G
  obtain ⟨β, hβ, hαβ⟩ : ∃ β ∈ G.roots, Valued.v (α - β) < 1 := by
    by_contra hcon
    push Not at hcon
    have h1 : 1 ≤ ((G.roots.map fun β => α - β).map Valued.v).prod :=
      Multiset.one_le_prod_of_one_le fun z hz => by
        obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hz
        obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.1 hw
        exact hcon β hβ
    rw [← map_multiset_prod, ← hspl.eval_eq_prod_roots_of_monic hGm, hGe] at h1
    exact (not_le.2 hg) h1
  have hβ0 : β ^ p - β + b = 0 := by
    rw [← hGe]
    exact (mem_roots hGm.ne_zero).1 hβ
  refine ⟨β, ?_, hβ0, hαβ⟩
  -- The root `β` lies in `L`.
  by_contra hβL
  set Gl : Polynomial L := X ^ p - (X - C (⟨b, hb⟩ : L)) with hGl
  have hGlmap : Gl.map (algebraMap L Ω) = G := by
    rw [hGl, hG]
    simp only [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C]
    rfl
  have hGlm : Gl.Monic := by
    rw [← Polynomial.monic_map_iff (f := algebraMap L Ω), hGlmap]
    exact hGm
  have haeval : ∀ y : Ω, aeval y Gl = y ^ p - y + b := fun y => by
    rw [aeval_def, eval₂_eq_eval_map, hGlmap, hGe]
  have hβint : IsIntegral L β := ⟨Gl, hGlm, by rw [← aeval_def, haeval, hβ0]⟩
  have hGsep : G.Separable := by
    have hder : derivative G = -1 := by
      rw [hG]
      simp [derivative_X_pow, CharP.cast_eq_zero]
    rw [Polynomial.separable_def, hder]
    exact isCoprime_one_right.neg_right
  have hGlsep : Gl.Separable := (Polynomial.separable_map (algebraMap L Ω)).1 (hGlmap ▸ hGsep)
  have hsep : IsSeparable L β :=
    hGlsep.of_dvd (minpoly.dvd L β (by rw [haeval, hβ0]))
  have hnot : β ∉ (⊥ : Subalgebra L Ω) := by
    rw [Algebra.mem_bot]
    rintro ⟨z, hz⟩
    exact hβL (hz ▸ z.2)
  obtain ⟨β', hne, hconj⟩ :=
    (notMem_iff_exists_ne_and_isConjRoot hsep (IsAlgClosed.splits _)).1 hnot
  have hβ'0 : β' ^ p - β' + b = 0 := by
    rw [← haeval]
    exact aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly.dvd L β (by rw [haeval, hβ0]))
      hconj.aeval_eq_zero
  have hθ0 : β' - β ≠ 0 := sub_ne_zero.2 hne.symm
  have hθ : (β' - β) ^ (p - 1) = 1 := by
    have h1 : (β' - β) ^ p = β' - β := by
      rw [sub_pow_char]
      linear_combination hβ'0 - hβ0
    have h2 : (β' - β) ^ (p - 1) * (β' - β) = 1 * (β' - β) := by
      rw [← pow_succ, Nat.sub_add_cancel hp1.le, one_mul, h1]
    exact mul_right_cancel₀ hθ0 h2
  have hvθ : Valued.v (β' - β) = 1 := by
    have h : Valued.v (β' - β) ^ (p - 1) = 1 := by rw [← map_pow, hθ, map_one]
    exact (pow_eq_one_iff_of_nonneg zero_le (Nat.sub_ne_zero_of_lt hp1)).1 h
  have hle := T3SplitCriterion.valuation_sub_le_of_isConjRoot Valued.v hH hβint hconj
    (⟨α, hα⟩ : L)
  rw [hvθ, Valuation.map_sub_swap] at hle
  exact (not_le.2 hαβ) hle

/-- **The Artin-Schreier root is not in `K`** (Volume 9, Lemma 7.13.22 of the handbook, the last claim). Let `K ⊆ L`, let conjugate elements over `L` have the same value, and let `T ^ p - T + b` satisfy (C1) over `K` with the bound `1`. Let `α ∈ L` with `v (α ^ p - α + b) < 1`. Then `L` contains a root `β ∉ K` of `T ^ p - T + b` with `v (α - β) < 1`. -/
theorem exists_artinSchreier_root_not_mem {K L : Subfield Ω} (hKL : K ≤ L)
    (hH : T3AxSenTate.IsHenselianIn L) {b : Ω} (hb : b ∈ K) (hcos : IsCriticalCoset p K 1 b 1)
    {α : Ω} (hα : α ∈ L) (hg : Valued.v (α ^ p - 1 * α + b) < 1) :
    ∃ β ∈ L, β ∉ K ∧ β ^ p - β + b = 0 ∧ Valued.v (α - β) < 1 := by
  rw [one_mul] at hg
  obtain ⟨β, hβL, hβ0, hαβ⟩ := exists_artinSchreier_root hH (hKL hb) hα hg
  refine ⟨β, hβL, fun hβK => ?_, hβ0, hαβ⟩
  have h := hcos.1 β hβK
  rw [one_mul, hβ0, map_zero] at h
  exact absurd h (not_lt.2 zero_le)

end T3CriticalCoset

end Singularity
