/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.GaussChoice
import Singularity.Statements.CubeFrame

/-!
# Criterion A: principalizing the derivative ideals

This file is item PC.7b.2 of Statement P, a step of the proof of P4 for the patching system `G(A)` (Proposition 11.4.1 of Volume 10 of the handbook). It proves Criterion A for the Taylor radius relation, from the expansion of the ball condition in derivative norms.

Let `t` and `W₁` be stable, `W` a log refinement of `W₁` and `x` the centre on `X_W` of a point `ζ`, log regular with a chart. The derivative ideals give ideals `a_n` and `b_n` for `n ≤ ν` with `a_0 = b_0 = 𝒪`, and the ball condition at a point `u` centred at `x` expands as `Bs_t(W, r)(u) ≤ |W|_u ↔ ∀ n, r^L |b_n|_u ≤ |a_n|_u`. This expansion is the input `hexp` here; it is proved separately. Assume that `a_n`, `b_n` are generated at `x` by monomials `e^(a n)` and `e^(b n)` of the chart, and that every `c_nm = a_m b_n + a_n b_m` is principal at `x`. Then the Taylor radius relation holds with `m₁ = e^(a s)`, `m₂ = e^(b s)` and `N = L`, for one index `s`.

## The proof

1. Divisibility. In a local ring, if `(f) + (g)` is principal and `f`, `g` are nonzerodivisors, then `f ∣ g` or `g ∣ f` (`dvd_or_dvd_of_isPrincipal_sup`). Monomials are nonzerodivisors, so for all `n` and `m` one of `e^(a m + b n)` and `e^(a n + b m)` divides the other.
2. Comparison at one point. Let `ζ` be a point centred at `x` at which no monomial vanishes (here the point `wW` over `w`), and choose `s` minimizing `|a_n|_ζ / |b_n|_ζ`. For every `n` and every point `v` centred at `x`, `|a_s|_v |b_n|_v ≤ |a_n|_v |b_s|_v` (`exists_index_le`). If `e^(a n + b s)` divides `e^(a s + b n)` this holds since the quotient has norm at most `1`. Otherwise `e^(a s + b n) ∣ e^(a n + b s)`, and at `ζ` the two norms are equal by the choice of `s`. Then the quotient has norm `1` at `ζ`, so it is not in the maximal ideal and is a unit. Hence the two norms agree at every `v` (`seminorm_eq_of_dvd_of_eq`).
3. One inequality. If no monomial vanishes at `v` and `t ≥ 0`, the conjunction `∀ n, t |b_n|_v ≤ |a_n|_v` is equivalent to `t |b_s|_v ≤ |a_s|_v`: multiply by `|b_s|_v > 0` and use step 2 (`exists_index_forall_iff`).
4. The monomial clause. The index `n₀` with `a n₀ = b n₀ = 0` gives, by step 2, `|a_s|_v ≤ |b_s|_v` at every `v`, which is the clause `|m₁|_u ≤ |m₂|_u` of the Taylor radius relation. In terms of `ζ`: the choice of `s` makes `|b_s|_ζ / |a_s|_ζ ≥ |b_{n₀}|_ζ / |a_{n₀}|_ζ = 1`, and this ratio transfers to every `v` by the same comparison.

The points `v` are the seminorms at the centres of the points `uW` read on the local ring at the centre of `wW`, through the identification of the stalks. Their bounds `≤ 1` and `< 1` on the maximal ideal are the axioms of a point of `X^beth`.

## Main results

* `Singularity.dvd_or_dvd_of_isPrincipal_sup`: step 1.
* `Singularity.seminorm_eq_of_dvd_of_eq`: the norms of `f ∣ g` agree everywhere once they agree at one point.
* `Singularity.LogChart.exists_index_le`, `Singularity.LogChart.exists_index_forall_iff`: steps 2 and 3.
* `Singularity.taylorRadiusAt_of_derivExpansion`: Criterion A from the expansion.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Singularity

section Ring

variable {R : Type*} [CommRing R] [IsLocalRing R]

/-- In a local ring, if `(f) + (g)` is principal and `f`, `g` are nonzerodivisors, then one of `f` and `g` divides the other. -/
theorem dvd_or_dvd_of_isPrincipal_sup {f g : R} (hf : f ∈ nonZeroDivisors R)
    (h : (Ideal.span {f} ⊔ Ideal.span {g}).IsPrincipal) : f ∣ g ∨ g ∣ f := by
  obtain ⟨d, hd⟩ := h.principal
  have hfd : f ∈ Ideal.span {d} := by
    rw [← Ideal.submodule_span_eq, ← hd]
    exact Ideal.mem_sup_left (Ideal.mem_span_singleton_self f)
  have hgd : g ∈ Ideal.span {d} := by
    rw [← Ideal.submodule_span_eq, ← hd]
    exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self g)
  have hdd : d ∈ Ideal.span {f} ⊔ Ideal.span {g} := by
    rw [hd]
    exact Submodule.mem_span_singleton_self d
  obtain ⟨x, rfl⟩ := Ideal.mem_span_singleton'.1 hfd
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 hgd
  obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.1 hdd
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hp
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 hq
  have h0 : (a * x + b * y - 1) * (x * d) = 0 := by
    linear_combination x * hpq
  have h1 : a * x + b * y = 1 := sub_eq_zero.1 ((mem_nonZeroDivisors_iff.1 hf).2 _ h0)
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one h1 with hx | hy
  · exact Or.inl (mul_dvd_mul_right (isUnit_of_mul_isUnit_right hx).dvd d)
  · exact Or.inr (mul_dvd_mul_right (isUnit_of_mul_isUnit_right hy).dvd d)

/-- If `f ∣ g` and `|g| = |f| ≠ 0` at one point `ζ` centred at the maximal ideal, then `|g|_v = |f|_v` at every point `v` bounded by `1`: the quotient has norm `1` at `ζ`, so it is a unit. -/
theorem seminorm_eq_of_dvd_of_eq {f g : R} (hfg : f ∣ g) {ζ v : MulRingSeminorm R}
    (hζm : ∀ x ∈ maximalIdeal R, ζ x < 1) (hζ0 : ζ f ≠ 0) (heq : ζ g = ζ f)
    (hv1 : ∀ x, v x ≤ 1) : v g = v f := by
  obtain ⟨c, rfl⟩ := hfg
  rw [map_mul] at heq
  have hc : ζ c = 1 := mul_left_cancel₀ hζ0 (heq.trans (mul_one _).symm)
  have hcu : IsUnit c := by
    by_contra hcu
    exact absurd hc (hζm c ((mem_maximalIdeal c).2 (mem_nonunits_iff.2 hcu))).ne
  obtain ⟨u, rfl⟩ := hcu
  have h1 : v ↑u * v ↑u⁻¹ = 1 := by rw [← map_mul, Units.mul_inv, map_one]
  have hvu : v ↑u = 1 := by
    have h2 := hv1 ↑u
    have h3 := hv1 ↑u⁻¹
    have h4 := apply_nonneg v (↑u⁻¹ : R)
    have h5 := apply_nonneg v (↑u : R)
    nlinarith
  rw [map_mul, hvu, mul_one]

omit [IsLocalRing R] in
/-- If `f ∣ g`, then `|g|_v ≤ |f|_v` at every point `v` bounded by `1`. -/
theorem seminorm_le_of_dvd {f g : R} (hfg : f ∣ g) {v : MulRingSeminorm R} (hv1 : ∀ x, v x ≤ 1) :
    v g ≤ v f := by
  obtain ⟨c, rfl⟩ := hfg
  rw [map_mul]
  exact mul_le_of_le_one_right (apply_nonneg _ _) (hv1 c)

omit [IsLocalRing R] in
/-- Step 3 of Criterion A: if `|a_s|_v |b_n|_v ≤ |a_n|_v |b_s|_v` for all `n` and `|b_s|_v ≠ 0`, then `∀ n, t |b_n|_v ≤ |a_n|_v` is equivalent to `t |b_s|_v ≤ |a_s|_v`. -/
theorem forall_le_iff_of_index_le {ι : Type*} {v : MulRingSeminorm R} {a b : ι → R} {s : ι}
    (hs : ∀ n, v (a s) * v (b n) ≤ v (a n) * v (b s)) (hbs : v (b s) ≠ 0) (t : ℝ) :
    (∀ n, t * v (b n) ≤ v (a n)) ↔ t * v (b s) ≤ v (a s) := by
  refine ⟨fun h => h s, fun h n => ?_⟩
  refine le_of_mul_le_mul_right ?_ ((apply_nonneg _ _).lt_of_ne hbs.symm)
  calc t * v (b n) * v (b s) = t * v (b s) * v (b n) := by ring
    _ ≤ v (a s) * v (b n) := mul_le_mul_of_nonneg_right h (apply_nonneg _ _)
    _ ≤ v (a n) * v (b s) := hs n

namespace LogChart

variable {P : Ideal R} (C : LogChart R P)

/-- Step 2 of Criterion A: with every `c_nm` principal, the index `s` minimizing `|e^(a n)|_ζ / |e^(b n)|_ζ` satisfies `|e^(a s)|_v |e^(b n)|_v ≤ |e^(a n)|_v |e^(b s)|_v` at every point `v` bounded by `1`. -/
theorem exists_index_le {ι : Type*} [Finite ι] [Nonempty ι] (a b : ι → C.monoid)
    (hc : ∀ n m, (Ideal.span {C.mono (a m + b n)} ⊔ Ideal.span {C.mono (a n + b m)}).IsPrincipal)
    {ζ : MulRingSeminorm R} (hζ1 : ∀ f, ζ f ≤ 1) (hζm : ∀ f ∈ maximalIdeal R, ζ f < 1)
    (hζ0 : ∀ e, ζ (C.mono e) ≠ 0) :
    ∃ s : ι, ∀ v : MulRingSeminorm R, (∀ f, v f ≤ 1) → ∀ n,
      v (C.mono (a s)) * v (C.mono (b n)) ≤ v (C.mono (a n)) * v (C.mono (b s)) := by
  have hpos : ∀ e, 0 < ζ (C.mono e) := fun e => (apply_nonneg _ _).lt_of_ne (hζ0 e).symm
  obtain ⟨s, hs⟩ := Finite.exists_min fun n => ζ (C.mono (a n)) / ζ (C.mono (b n))
  refine ⟨s, fun v hv1 n => ?_⟩
  have hmin : ζ (C.mono (a s + b n)) ≤ ζ (C.mono (a n + b s)) := by
    rw [C.mono_add, C.mono_add, map_mul, map_mul]
    exact (div_le_div_iff₀ (hpos _) (hpos _)).1 (hs n)
  rw [← map_mul, ← map_mul, ← C.mono_add, ← C.mono_add]
  rcases dvd_or_dvd_of_isPrincipal_sup (C.mono_mem _) (hc n s) with h | h
  · exact (seminorm_eq_of_dvd_of_eq h hζm (hζ0 _)
      (le_antisymm (seminorm_le_of_dvd h hζ1) hmin) hv1).symm.le
  · exact seminorm_le_of_dvd h hv1

/-- Criterion A, the choice of `n_s`: with every `c_nm` principal at the chart, one index decides the conjunction `∀ n, t |b_n| ≤ |a_n|` at every point centred at `x` at which no monomial vanishes. -/
theorem exists_index_forall_iff {ι : Type*} [Finite ι] [Nonempty ι] (a b : ι → C.monoid)
    (hc : ∀ n m, (Ideal.span {C.mono (a m + b n)} ⊔ Ideal.span {C.mono (a n + b m)}).IsPrincipal)
    {ζ : MulRingSeminorm R} (hζ1 : ∀ f, ζ f ≤ 1) (hζm : ∀ f ∈ maximalIdeal R, ζ f < 1)
    (hζ0 : ∀ e, ζ (C.mono e) ≠ 0) :
    ∃ s : ι, ∀ v : MulRingSeminorm R, (∀ f, v f ≤ 1) → (∀ e, v (C.mono e) ≠ 0) → ∀ t : ℝ, 0 ≤ t →
      ((∀ n, t * v (C.mono (b n)) ≤ v (C.mono (a n))) ↔ t * v (C.mono (b s)) ≤ v (C.mono (a s))) := by
  obtain ⟨s, hs⟩ := C.exists_index_le a b hc hζ1 hζm hζ0
  exact ⟨s, fun v hv1 hv0 t _ =>
    forall_le_iff_of_index_le (a := fun n => C.mono (a n)) (b := fun n => C.mono (b n))
      (hs v hv1) (hv0 _) t⟩

end LogChart

end Ring

/-- Criterion A from the derivative expansion. The data of `TaylorRadiusAt` other than the monomials are given. The monomials `e^(a n)` and `e^(bb n)` of the chart `CW` at the centre `x` of `wW` generate `a_n` and `b_n`, with `a n₀ = bb n₀ = 0` (the index `n = 0`). `hc` is the principality of the `c_nm`, `hw0` says that no monomial vanishes at `wW`, and `hexp` is the expansion `Bs ≤ |W| ↔ ∀ n, r^L |b_n| ≤ |a_n|` at the points `u`, together with the nonvanishing of the monomials there.

The index `s` is chosen at `wW` (`LogChart.exists_index_le`), and the relation holds with `m₁ = e^(a s)`, `m₂ = e^(bb s)` and `N = L`. The clause `|m₁|_u ≤ |m₂|_u` comes from `n₀`: the choice of `s` gives `|bb s|/|a s| ≥ |bb n₀|/|a n₀| = 1` at `wW`, and the comparison of step 2 transfers `|a s| |bb n₀| ≤ |a n₀| |bb s|` to every point `uW`. The bounds `≤ 1` and `< 1` on the maximal ideal at `wW` and `uW` are the axioms of a point of `X^beth`. -/
theorem taylorRadiusAt_of_derivExpansion (p : ℕ) {X : Scheme.{u}} {π Ξ W : X.IdealSheafData}
    {P : BethPoint X → Prop} {w : BethPoint X} {YΞ YW : Scheme.{u}} {fΞ : YΞ ⟶ X} {fW : YW ⟶ X}
    (hfΞ : IsNormalizedBlowup fΞ Ξ) (hfW : IsNormalizedBlowup fW W)
    {wΞ : BethPoint YΞ} {wW : BethPoint YW} (hwΞ : wΞ.LiesOver fΞ w) (hwW : wW.LiesOver fW w)
    (CΞ : LogChart (YΞ.presheaf.stalk wΞ.centre) (pullbackIdealAt fΞ π wΞ.centre)) {s : ℕ}
    (b : Fin s → YΞ.presheaf.stalk wΞ.centre)
    (hb : ∃ _ : ExpChar (ResidueField (YΞ.presheaf.stalk wΞ.centre)) p,
      IsAbsolutePBasis p (fun m => residue _ (b m))) {τ} (hτ : IsLogTaylorMap CΞ b τ)
    (CW : LogChart (YW.presheaf.stalk wW.centre) (pullbackIdealAt fW π wW.centre)) {s' : ℕ}
    (b' : Fin s' → YW.presheaf.stalk wW.centre)
    (hb' : ∃ _ : ExpChar (ResidueField (YW.presheaf.stalk wW.centre)) p,
      IsAbsolutePBasis p (fun m => residue _ (b' m))) (hτ' : ∃ τ', IsLogTaylorMap CW b' τ')
    (hΞW : (pullbackIdealAt fW Ξ wW.centre).IsPrincipal)
    {ι : Type*} [Finite ι] (n₀ : ι) (a bb : ι → CW.monoid) (ha₀ : a n₀ = 0) (hb₀ : bb n₀ = 0)
    (hc : ∀ n m,
      (Ideal.span {CW.mono (a m + bb n)} ⊔ Ideal.span {CW.mono (a n + bb m)}).IsPrincipal)
    (hw0 : ∀ e, wW.seminorm (CW.mono e) ≠ 0) {L : ℕ} (hL : 0 < L)
    (hexp : ∀ (u : BethPoint X) (uΞ : BethPoint YΞ) (uW : BethPoint YW), P u →
      0 < u.idealNorm Ξ → 0 < u.idealNorm W →
      uΞ.LiesOver fΞ u → (hΞ : uΞ.centre = wΞ.centre) → uW.LiesOver fW u →
      (hW : uW.centre = wW.centre) →
      (∀ e, uW.seminorm ((YW.presheaf.stalkCongr (.of_eq hW.symm)).hom.hom (CW.mono e)) ≠ 0) ∧
      ∀ r ∈ Set.Icc (0 : ℝ) 1,
        (BallSupLE τ (pullbackIdealAt fΞ W wΞ.centre) uΞ hΞ r (u.idealNorm W) ↔
          ∀ n, r ^ L *
              uW.seminorm ((YW.presheaf.stalkCongr (.of_eq hW.symm)).hom.hom (CW.mono (bb n))) ≤
            uW.seminorm ((YW.presheaf.stalkCongr (.of_eq hW.symm)).hom.hom (CW.mono (a n))))) :
    TaylorRadiusAt p π Ξ W P w := by
  have : Nonempty ι := ⟨n₀⟩
  obtain ⟨s₀, hs₀⟩ := CW.exists_index_le a bb hc wW.le_one wW.lt_one hw0
  refine ⟨YΞ, YW, fΞ, fW, hfΞ, hfW, wΞ, wW, hwΞ, hwW, CΞ, s, b, hb, τ, hτ, CW, s', b', hb', hτ',
    hΞW, a s₀, bb s₀, L, hL, ?_⟩
  intro u uΞ uW hu hΞ0 hW0 huΞ hΞ huW hW
  obtain ⟨hv0, hiff⟩ := hexp u uΞ uW hu hΞ0 hW0 huΞ hΞ huW hW
  have hle := hs₀ (comapSeminorm uW.seminorm (YW.presheaf.stalkCongr (.of_eq hW.symm)).hom.hom)
    fun _ => uW.le_one _
  refine ⟨?_, fun r hr => (hiff r hr).trans ?_⟩
  · have h₀ := hle n₀
    rw [ha₀, hb₀, CW.mono_zero, map_one, mul_one, one_mul] at h₀
    simpa only [comapSeminorm_apply] using h₀
  · simpa only [comapSeminorm_apply] using
      forall_le_iff_of_index_le (a := fun n => CW.mono (a n)) (b := fun n => CW.mono (bb n))
        hle (by simpa only [comapSeminorm_apply] using hv0 (bb s₀)) (r ^ L)

end Singularity
