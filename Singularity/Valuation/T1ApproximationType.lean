/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Basic.Real.Embedding
import Mathlib.RingTheory.Valuation.RankOne
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Singularity.Valuation.T1DistanceLink

/-!
# The approximation type and the endpoint of Target T1

This file is part of the Lean proof of Target T1 (milestone S10). Level 1 of the Lean plan (`Singularity.Valuation.TranscendentalDistance`) and its links to Level 2 (`Singularity.Valuation.T1DistanceLink` and `Singularity.Valuation.T1TieLink`) take two facts as hypotheses: the approximation type `Singularity.IsTranscendentalPseudoLimit W c t`, and an endpoint of the values `w (t - a)` with `a ∈ K`. This file proves the approximation type from the data of Target T1 and one named hypothesis, and it finds the correct form of the endpoint. This is Lemma A2 of the proof of T1.

## The setting

Let `K ⊆ F` be fields, let `W` be a valuation subring of `F`, and let `w` be its valuation. Let `v` be a valuation on `K` with values in the value group with zero of `W`, such that `F` is an immediate extension of `K` (`Singularity.ImmediateOver v W.valuation`). Let `t ∈ F` not be in `K`. In Target T1, `K = B^h`, `F = K(t)^h`, and `t` generates the defect Artin-Schreier extension. The value group has rank one, so it is `MulArchimedean`. We use multiplicative notation: a smaller value means that `t` is nearer to `K`.

## Main definitions

* `Singularity.PseudoCauchyTranscendental v`: each pseudo Cauchy sequence in `K` without a limit in `K` is of transcendental type. This is the conclusion of Theorem 3 of [Kap42] for algebraically maximal fields. It is the one deep hypothesis of this file.
* `Singularity.realEndpoint φ S`: the infimum in `ℝ≥0` of the image of a set `S` of values under an order embedding `φ` of the value group with zero into `ℝ≥0`.

## Main results

* `Singularity.ImmediateOver.exists_valuation_sub_lt`: no element of `K` is a best approximation of `t` (A2.1).
* `Singularity.ImmediateOver.exists_pseudoLimit`: if the value group is `MulArchimedean`, there is a pseudo Cauchy sequence `c` in `K` with the limit `t`, whose values `w (t - c n)` are cofinal in the values `w (t - a)`, and with no limit in `K` (A2.2 and A2.3).
* `Singularity.ImmediateOver.exists_isTranscendentalPseudoLimit`: with `Singularity.PseudoCauchyTranscendental v`, the sequence is of transcendental type. This gives the hypothesis `Singularity.IsTranscendentalPseudoLimit W c t` of Levels 1 and 2.
* `Singularity.pseudoCauchyTranscendental_comap`: Lemmas A2.5 and A2.6. Let `Ω` be an algebraically closed field over `K` with a valuation `u`, and let each element of `Ω` that is algebraic over `K` have a best approximation in `K` (A2.4). Then `Singularity.PseudoCauchyTranscendental` holds for the restriction of `u` to `K`.
* `Singularity.ImmediateOver.exists_isTranscendentalPseudoLimit_of_best`: the two results together.
* `Singularity.ImmediateOver.isGLB_iff`: a value `g` is the greatest lower bound of the values `w (t - a)` if and only if `φ g` is the real endpoint.
* `Singularity.ImmediateOver.exists_lowerBound_iff`: the hypothesis `hℓ` of `Singularity.Valuation.T1DistanceLink` with `ℓ ≠ 0` holds for some `ℓ` if and only if the real endpoint is not `0`, that is, if and only if the distance of `t` from `K` is finite.
* `Singularity.ImmediateOver.exists_isGLB_iff`: the hypothesis `hglb` of `Singularity.Valuation.T1TieLink` holds for some `Λ ≠ 0` if and only if the real endpoint is not `0` and is the image of a value.
* `Singularity.exists_strictMono_nnreal` and `Singularity.ImmediateOver.exists_realEndpoint`: a `MulArchimedean` value group with zero has an order embedding into `ℝ≥0`, and the real endpoint is the greatest lower bound of the real values. It is never attained.

## The proof

The approximation type. Since `F` is immediate over `K`, for each `a ∈ K` there is `a' ∈ K` with `w (t - a') < w (t - a)` (A2.1). Take `e ∈ K` with `w (t - a) = v e`. Then `(t - a) / e` has the value `1`, so it is near some `r ∈ K`, and `a' = a + r e` is nearer to `t`. The rank one embedding `φ` gives a sequence `d n` with `φ (w (t - d n)) < E + 1 / (n + 1)`, where `E` is the real endpoint. Each step improves the better of `c n` and `d (n + 1)`. So the values `w (t - c n)` decrease strictly and are cofinal (A2.2). Strictly decreasing distances give `w (c σ - c ρ) = w (t - c ρ)` for `ρ < σ`. So `c` is pseudo Cauchy with the limit `t`. A limit `b ∈ K` would have `w (t - b) ≤ w (t - c n)` for each `n`, which contradicts cofinality (A2.3).

The transcendental type. Let `x n` be the image of `c n` in `Ω`, and let `α ∈ Ω`. Either `α` is a limit of `x`, or the values `u (x n - α)` are constant from some index on. This is the dichotomy of Kaplansky. If `α` is algebraic over `K` and a limit, then its best approximation `b ∈ K` is also a limit, which is false. Each value `u (f (x n))` is the product of `u` of the leading coefficient and of the values `u (x n - α)` over the roots `α` of `f` in `Ω` (A2.6). So it is constant from some index on.

The endpoint. Let `S` be the set of values `w (t - a)`, and let `E = inf φ (S)` in `ℝ≥0`. The set `S` has no minimum, and it contains each value above one of its elements, since `F` is immediate (Corollary A2.1.1). If `g` is the greatest lower bound of `S` in the value group, then each value above `g` is in `S`, and `g` is not in `S`. So the values are dense above `g`. If `φ g < E`, the density gives `y > 1` with `φ g φ y < E`, and `g y ∈ S` is a contradiction. The density near `1` is proved by contradiction: if `m = inf {φ y : 1 < y} > 1`, take `y₁` with `φ y₁ < m²`, then `1 < y₂ < y₁`, and `φ y₁ = φ y₂ φ (y₁ / y₂) ≥ m²`.

## The form of the endpoint

The distance `δ = sup {ν(t - a) : a ∈ K}` of the proof of T1 is in `ℝ ∪ {∞}`, not in the value group. For `Γ = ℤ^m` with `m ≥ 2`, the real number `δ` need not be in the image of `Γ`, not even in `ℚΓ`. So:

* The form `hℓ` of `Singularity.Valuation.T1DistanceLink`, with `ℓ ∈ Γ₀` and `ℓ ≠ 0`, is correct and holds whenever `δ < ∞` (`Singularity.ImmediateOver.exists_lowerBound_iff`). But it is only a lower bound. It is the endpoint only if `φ ℓ = E`.
* The form `IsGLB` of `Singularity.Valuation.T1TieLink`, with an element `Λ ∈ F`, holds exactly when `E ≠ 0` is in `φ (Γ)` (`Singularity.ImmediateOver.exists_isGLB_iff`). Over `K` this is true for the distance zero (`Λ = 1`) and false in general. Step 1 of A9.10 (the tame base change `K'`) puts the endpoint into the value group of `K'`, so it supplies `Λ` over `K'` in the tie case.
* The canonical form is the real endpoint `E = Singularity.realEndpoint φ S` with `IsGLB (φ '' S) E`. Both forms above follow from it when they are true: `hℓ` holds for each `ℓ` with `φ ℓ ≤ E`, and `IsGLB S (w Λ)` holds if and only if `φ (w Λ) = E`.

## What is not proved

* `Singularity.PseudoCauchyTranscendental v` is a hypothesis. For an algebraically maximal field it is Theorem 3 of [Kap42]. In Target T1 it follows from the hypothesis `hbest` of `Singularity.pseudoCauchyTranscendental_comap`, the best approximation of algebraic elements (A2.4). That needs `K` henselian and defectless, which is the generalized stability theorem of [Kuh10] for `B = k(x)` (Level 4 of the Lean plan). The finite case is in `Singularity.Valuation.DefectlessBestApproximation`.
* The extension `u` of `v` to an algebraically closed field `Ω` is given, with `v` equivalent to the restriction of `u`.
* The tame base change of Step 1 of A9.10, which makes the endpoint a value, is not proved.

Target T1 is not proved here. Local uniformization in characteristic `p` in dimension 4 or more is open, and this file does not prove it.

## References

* [Kap42] I. Kaplansky, "Maximal fields with valuations", Duke Math. J. 9 (1942), Theorem 3.
* [Kuh10] F.-V. Kuhlmann, "Elimination of ramification I: the generalized stability theorem", Trans. Amer. Math. Soc. 362 (2010).
* The handbook, Volume 9, Chapter 4, Section 4.3, and the proof of T1, Lemma A2 and Section A9.10.
-/

open Polynomial

open scoped NNReal

namespace Singularity

section Descent

/-- **A strictly decreasing sequence below a given one.** Let each `a` have some `a'` with `g a' < g a`. Then for each sequence `d` there is a sequence `c` such that `g (c n)` decreases strictly and `g (c n) ≤ g (d n)` for each `n`. -/
theorem exists_strictAnti_le {α β : Type*} [LinearOrder β] (g : α → β)
    (hbetter : ∀ a, ∃ a', g a' < g a) (d : ℕ → α) :
    ∃ c : ℕ → α, StrictAnti (fun n => g (c n)) ∧ ∀ n, g (c n) ≤ g (d n) := by
  choose b hb using hbetter
  let c : ℕ → α := fun n => Nat.rec (motive := fun _ => α) (b (d 0))
    (fun n x => b (if g x ≤ g (d (n + 1)) then x else d (n + 1))) n
  have hstep : ∀ n, g (c (n + 1)) < g (c n) ∧ g (c (n + 1)) < g (d (n + 1)) := by
    intro n
    show g (b (if g (c n) ≤ g (d (n + 1)) then c n else d (n + 1))) < g (c n) ∧
      g (b (if g (c n) ≤ g (d (n + 1)) then c n else d (n + 1))) < g (d (n + 1))
    split_ifs with h
    · exact ⟨hb _, (hb _).trans_le h⟩
    · exact ⟨(hb _).trans (not_le.mp h), hb _⟩
  refine ⟨c, strictAnti_nat_of_succ_lt fun n => (hstep n).1, fun n => ?_⟩
  cases n with
  | zero => exact (hb _).le
  | succ n => exact (hstep n).2.le

end Descent

section Limit

variable {K F : Type*} [Field K] [Field F] [Algebra K F] {W : ValuationSubring F} {t : F}

/-- If `y` is nearer to `t` than `x`, then `w (y - x) = w (t - x)`. -/
theorem valuation_sub_eq_of_lt_valuation_sub {x y : F}
    (h : W.valuation (t - y) < W.valuation (t - x)) : W.valuation (y - x) = W.valuation (t - x) := by
  rw [show y - x = (t - x) - (t - y) by ring]
  exact Valuation.map_sub_eq_of_lt_left _ h

/-- **Strictly decreasing distances give a limit.** If the values `w (t - c n)` decrease strictly, then `t` is a limit of `c`. -/
theorem isPseudoLimit_of_strictAnti {c : ℕ → K}
    (hc : StrictAnti fun n => W.valuation (t - algebraMap K F (c n))) :
    IsPseudoLimit W (fun n => algebraMap K F (c n)) t := fun _ _ h =>
  (valuation_sub_eq_of_lt_valuation_sub (hc h)).symm

/-- **Strictly decreasing distances give a pseudo Cauchy sequence.** -/
theorem isPseudoCauchySeq_of_strictAnti {c : ℕ → K}
    (hc : StrictAnti fun n => W.valuation (t - algebraMap K F (c n))) :
    IsPseudoCauchySeq W (fun n => algebraMap K F (c n)) := fun ρ σ τ hρσ hστ => by
  have h := isPseudoLimit_of_strictAnti hc
  have h1 := h σ τ hστ
  have h2 := h ρ σ hρσ
  dsimp only at h1 h2 ⊢
  rw [← h1, ← h2]
  exact hc hρσ

/-- **No limit in `K`** (A2.3). If the values `w (t - c n)` decrease strictly and are cofinal in the values `w (t - a)`, then no `b ∈ K` is a limit of `c`. -/
theorem not_isPseudoLimit_of_cofinal {c : ℕ → K}
    (hc : StrictAnti fun n => W.valuation (t - algebraMap K F (c n)))
    (hcof : ∀ a : K, ∃ n, W.valuation (t - algebraMap K F (c n)) <
      W.valuation (t - algebraMap K F a)) (b : K) :
    ¬ IsPseudoLimit W (fun n => algebraMap K F (c n)) (algebraMap K F b) := by
  intro hb
  obtain ⟨n, hn⟩ := hcof b
  have h1 : W.valuation (algebraMap K F b - algebraMap K F (c (n + 1))) =
      W.valuation (t - algebraMap K F (c (n + 1))) :=
    (hb (n + 1) (n + 2) (by omega)).trans
      (isPseudoLimit_of_strictAnti hc (n + 1) (n + 2) (by omega)).symm
  have hlt : W.valuation (t - algebraMap K F (c (n + 1))) < W.valuation (t - algebraMap K F b) :=
    (hc (Nat.lt_succ_self n)).trans hn
  have h2 : W.valuation (algebraMap K F b - algebraMap K F (c (n + 1))) =
      W.valuation (t - algebraMap K F b) := by
    rw [show algebraMap K F b - algebraMap K F (c (n + 1)) =
      (t - algebraMap K F (c (n + 1))) - (t - algebraMap K F b) by ring]
    exact Valuation.map_sub_eq_of_lt_right _ hlt
  rw [h1] at h2
  exact hlt.ne h2

end Limit

section Immediate

variable {K F Γ₀ : Type*} [Field K] [Field F] [Algebra K F] [LinearOrderedCommGroupWithZero Γ₀]
  {v : Valuation K Γ₀} {w : Valuation F Γ₀}

/-- **No best approximation** (A2.1). Let `F` be immediate over `K` and `t ∉ K`. Then for each `a ∈ K` there is `a' ∈ K` with `w (t - a') < w (t - a)`. -/
theorem ImmediateOver.exists_valuation_sub_lt (hL : ImmediateOver v w) {t : F}
    (ht : t ∉ Set.range (algebraMap K F)) (a : K) :
    ∃ a' : K, w (t - algebraMap K F a') < w (t - algebraMap K F a) := by
  have hφ : t - algebraMap K F a ≠ 0 := fun h => ht ⟨a, (sub_eq_zero.mp h).symm⟩
  obtain ⟨e, he⟩ := hL.exists_valuation_eq _ hφ
  have hw0 : w (t - algebraMap K F a) ≠ 0 := (Valuation.ne_zero_iff w).mpr hφ
  have hwE : w (algebraMap K F e) = w (t - algebraMap K F a) := by
    rw [hL.valuation_algebraMap, he]
  have hE : algebraMap K F e ≠ 0 := by
    intro h0
    apply hw0
    rw [← hwE, h0, map_zero]
  have h1 : w ((t - algebraMap K F a) / algebraMap K F e) = 1 := by
    rw [map_div₀, hwE, div_self hw0]
  obtain ⟨r, hr⟩ := hL.exists_valuation_sub_lt_one _ h1
  refine ⟨a + r * e, ?_⟩
  have hdec : t - algebraMap K F (a + r * e) =
      ((t - algebraMap K F a) / algebraMap K F e - algebraMap K F r) * algebraMap K F e := by
    rw [sub_mul, div_mul_cancel₀ _ hE, map_add, map_mul]
    ring
  rw [hdec, map_mul, hwE]
  calc _ < 1 * w (t - algebraMap K F a) := mul_lt_mul_of_pos_right hr (zero_lt_iff.mpr hw0)
    _ = _ := one_mul _

/-- **The values are closed upwards** (Corollary A2.1.1). Let `F` be immediate over `K`. If `w (t - a) < w y` with `y ≠ 0`, then `w y = w (t - a')` for some `a' ∈ K`. -/
theorem ImmediateOver.exists_valuation_sub_eq (hL : ImmediateOver v w) {t y : F} {a : K}
    (hy : y ≠ 0) (hlt : w (t - algebraMap K F a) < w y) :
    ∃ a' : K, w (t - algebraMap K F a') = w y := by
  obtain ⟨e, he⟩ := hL.exists_valuation_eq y hy
  rw [← hL.valuation_algebraMap] at he
  refine ⟨a + e, ?_⟩
  rw [map_add, ← sub_sub, he]
  rw [he] at hlt
  exact Valuation.map_sub_eq_of_lt_right _ hlt

end Immediate

section Embedding

open Multiplicative WithZero

/-- **A rank one value group embeds into `ℝ≥0`.** A `MulArchimedean` linearly ordered commutative group with zero has a strictly monotone homomorphism into `ℝ≥0`. The proof follows `Valuation.nonempty_rankOne_iff_mulArchimedean`. -/
theorem exists_strictMono_nnreal (Γ₀ : Type*) [LinearOrderedCommGroupWithZero Γ₀]
    [MulArchimedean Γ₀] : ∃ φ : Γ₀ →*₀ ℝ≥0, StrictMono φ := by
  obtain ⟨f, hf⟩ := Archimedean.exists_orderAddMonoidHom_real_injective (Additive Γ₀ˣ)
  let e := AddMonoidHom.toMultiplicativeRight (α := Γ₀ˣ) (β := ℝ) f
  have he : StrictMono e := by
    simp only [AddMonoidHom.coe_toMultiplicativeRight, AddMonoidHom.coe_ofClass, e]
    exact StrictMono.comp strictMono_id (f.monotone'.strictMono_of_injective hf)
  let rf : Multiplicative ℝ →* ℝ≥0ˣ := {
    toFun x := Units.mk0 (.mk ((2 : ℝ) ^ (log (M := ℝ) x)) (by positivity)) <| by
      simp only [ne_eq, NNReal.eq_iff, NNReal.coe_mk, NNReal.coe_zero]
      positivity
    map_one' := by ext; simp
    map_mul' _ _ := by ext; simp [Real.rpow_add] }
  have H : StrictMono (map' (rf.comp e)) := by
    refine map'_strictMono ?_
    intro a b h
    simpa [← Units.val_lt_val, ← NNReal.coe_lt_coe, rf] using he h
  exact ⟨withZeroUnitsEquiv.toMonoidWithZeroHom.comp <| (map' (rf.comp e)).comp
      withZeroUnitsEquiv.symm.toMonoidWithZeroHom,
    withZeroUnitsEquiv_strictMono.comp <| H.comp withZeroUnitsEquiv_symm_strictMono⟩

end Embedding

section Endpoint

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

/-- **The real endpoint.** The infimum in `ℝ≥0` of the image of a set `S` of values under `φ`. For the set of values `w (t - a)`, it is the endpoint `exp (-δ)` of the proof of T1, where `δ ∈ ℝ ∪ {∞}` is the distance of `t` from `K`. -/
noncomputable def realEndpoint (φ : Γ₀ →*₀ ℝ≥0) (S : Set Γ₀) : ℝ≥0 :=
  sInf (φ '' S)

variable {φ : Γ₀ →*₀ ℝ≥0} {S : Set Γ₀}

/-- The real endpoint is the greatest lower bound of the real values. -/
theorem isGLB_realEndpoint (hS : S.Nonempty) : IsGLB (φ '' S) (realEndpoint φ S) :=
  isGLB_csInf (hS.image φ) (OrderBot.bddBelow _)

theorem realEndpoint_le {s : Γ₀} (hs : s ∈ S) : realEndpoint φ S ≤ φ s :=
  csInf_le (OrderBot.bddBelow _) (Set.mem_image_of_mem φ hs)

theorem le_realEndpoint (hS : S.Nonempty) {r : ℝ≥0} (h : ∀ s ∈ S, r ≤ φ s) :
    r ≤ realEndpoint φ S :=
  le_csInf (hS.image φ) (by rintro _ ⟨s, hs, rfl⟩; exact h s hs)

theorem pos_of_strictMono (hφ : StrictMono φ) {g : Γ₀} (hg : g ≠ 0) : 0 < φ g := by
  simpa using hφ (zero_lt_iff.mpr hg)

/-- **The endpoint is not attained.** If `S` has no minimum, then the real endpoint is smaller than each real value. -/
theorem realEndpoint_lt (hφ : StrictMono φ) (hmin : ∀ s ∈ S, ∃ s' ∈ S, s' < s) {s : Γ₀}
    (hs : s ∈ S) : realEndpoint φ S < φ s := by
  obtain ⟨s', hs', hlt⟩ := hmin s hs
  exact (realEndpoint_le hs').trans_lt (hφ hlt)

/-- **Small values.** If `S` is a nonempty set of nonzero values without a minimum, then the nonzero values have arbitrarily small real images. -/
theorem exists_ne_zero_lt (hφ : StrictMono φ) (hS0 : (0 : Γ₀) ∉ S) (hS : S.Nonempty)
    (hmin : ∀ s ∈ S, ∃ s' ∈ S, s' < s) {r : ℝ≥0} (hr : 0 < r) : ∃ γ : Γ₀, γ ≠ 0 ∧ φ γ < r := by
  obtain ⟨s, hs⟩ := hS
  obtain ⟨s', hs', hlt⟩ := hmin s hs
  have hs0 : s ≠ 0 := fun h => hS0 (h ▸ hs)
  have hs'0 : s' ≠ 0 := fun h => hS0 (h ▸ hs')
  have hφs := pos_of_strictMono hφ hs0
  have hq : φ (s' / s) < 1 := by
    rw [map_div₀, div_lt_one hφs]
    exact hφ hlt
  obtain ⟨n, hn⟩ := NNReal.exists_pow_lt_of_lt_one (div_pos hr hφs) hq
  refine ⟨s * (s' / s) ^ n, mul_ne_zero hs0 (pow_ne_zero _ (div_ne_zero hs'0 hs0)), ?_⟩
  rw [map_mul, map_pow]
  calc φ s * φ (s' / s) ^ n < φ s * (r / φ s) := mul_lt_mul_of_pos_left hn hφs
    _ = r := mul_div_cancel₀ r hφs.ne'

/-- **A nonzero lower bound exists if and only if the endpoint is not `0`.** In additive notation: some value `λ ∈ Γ` is at most each distance `ν(t - a)` if and only if `δ < ∞`. -/
theorem exists_lowerBound_iff_realEndpoint_ne_zero (hφ : StrictMono φ) (hS0 : (0 : Γ₀) ∉ S)
    (hS : S.Nonempty) (hmin : ∀ s ∈ S, ∃ s' ∈ S, s' < s) :
    (∃ ℓ : Γ₀, ℓ ≠ 0 ∧ ∀ s ∈ S, ℓ ≤ s) ↔ realEndpoint φ S ≠ 0 := by
  constructor
  · rintro ⟨ℓ, hℓ0, hℓ⟩
    exact ((pos_of_strictMono hφ hℓ0).trans_le
      (le_realEndpoint hS fun s hs => hφ.monotone (hℓ s hs))).ne'
  · intro he
    obtain ⟨γ, hγ0, hγ⟩ := exists_ne_zero_lt hφ hS0 hS hmin (pos_iff_ne_zero.mpr he)
    exact ⟨γ, hγ0, fun s hs => (hφ.lt_iff_lt.mp (hγ.trans_le (realEndpoint_le hs))).le⟩

/-- **Values near `1`.** Let `g` be the greatest lower bound of a set `S` with no minimum that contains each value above one of its elements. Let `g ≠ 0`. Then for each real `r > 1` there is a value `y` with `1 < φ y < r`. -/
theorem exists_one_lt_lt_of_isGLB (hφ : StrictMono φ) (hS : S.Nonempty)
    (hmin : ∀ s ∈ S, ∃ s' ∈ S, s' < s) (hup : ∀ s ∈ S, ∀ γ, s < γ → γ ∈ S) {g : Γ₀}
    (hg : IsGLB S g) (hg0 : g ≠ 0) {r : ℝ≥0} (hr : 1 < r) : ∃ y : Γ₀, 1 < φ y ∧ φ y < r := by
  have hgt : ∀ γ, g < γ → γ ∈ S := fun γ hγ => by
    by_contra hγS
    have hlow : γ ∈ lowerBounds S := fun s hs => by
      by_contra h
      exact hγS (hup s hs γ (not_le.mp h))
    exact (not_le.mpr hγ) (hg.2 hlow)
  have hgS : g ∉ S := fun hgS => by
    obtain ⟨s', hs', hlt'⟩ := hmin g hgS
    exact (not_le.mpr hlt') (hg.1 hs')
  have hφg := pos_of_strictMono hφ hg0
  -- the values are dense above `1`
  have hdense : ∀ y : Γ₀, 1 < φ y → ∃ y' : Γ₀, 1 < φ y' ∧ φ y' < φ y := by
    intro y hy
    have hgy : g < g * y := by
      apply hφ.lt_iff_lt.mp
      rw [map_mul]
      exact lt_mul_of_one_lt_right hφg hy
    obtain ⟨s', hs', hlt'⟩ := hmin _ (hgt _ hgy)
    have hgs' : g < s' := lt_of_le_of_ne (hg.1 hs') fun h => hgS (h ▸ hs')
    refine ⟨s' / g, ?_, ?_⟩
    · rw [map_div₀, one_lt_div hφg]
      exact hφ hgs'
    · rw [map_div₀, div_lt_iff₀ hφg, mul_comm, ← map_mul]
      exact hφ hlt'
  obtain ⟨s, hs⟩ := hS
  have hgs : g < s := lt_of_le_of_ne (hg.1 hs) fun h => hgS (h ▸ hs)
  have hne : (φ '' {y | 1 < φ y}).Nonempty :=
    ⟨_, s / g, by rw [Set.mem_ofPred_eq, map_div₀, one_lt_div hφg]; exact hφ hgs, rfl⟩
  by_contra hno
  push Not at hno
  set m := sInf (φ '' {y | 1 < φ y})
  have hrm : r ≤ m := le_csInf hne (by rintro _ ⟨y, hy, rfl⟩; exact hno y hy)
  have hm1 : 1 < m := hr.trans_le hrm
  have hm0 : 0 < m := zero_lt_one.trans hm1
  have hmm : m < m * m := lt_mul_of_one_lt_right hm0 hm1
  obtain ⟨_, ⟨y₁, hy₁, rfl⟩, hy₁m⟩ := exists_lt_of_csInf_lt hne hmm
  obtain ⟨y₂, hy₂, hy₂₁⟩ := hdense y₁ hy₁
  have hy₂0 : y₂ ≠ 0 := fun h => by simp [h] at hy₂
  have hφy₂ : 0 < φ y₂ := pos_of_strictMono hφ hy₂0
  have h2 : m ≤ φ y₂ := csInf_le (OrderBot.bddBelow _) ⟨y₂, hy₂, rfl⟩
  have h3 : m ≤ φ (y₁ / y₂) := csInf_le (OrderBot.bddBelow _)
    ⟨y₁ / y₂, by rw [Set.mem_ofPred_eq, map_div₀, one_lt_div hφy₂]; exact hy₂₁, rfl⟩
  have h4 : φ y₁ = φ y₂ * φ (y₁ / y₂) := by
    rw [map_div₀, mul_div_cancel₀ _ hφy₂.ne']
  have : m * m ≤ φ y₁ := h4 ▸ mul_le_mul' h2 h3
  exact (not_le.mpr hy₁m) this

/-- **The greatest lower bound in the value group** (the corrected endpoint). Let `S` be a nonempty set of nonzero values with no minimum that contains each value above one of its elements. Then a value `g` is the greatest lower bound of `S` if and only if `φ g` is the real endpoint. -/
theorem isGLB_iff_eq_realEndpoint (hφ : StrictMono φ) (hS0 : (0 : Γ₀) ∉ S) (hS : S.Nonempty)
    (hmin : ∀ s ∈ S, ∃ s' ∈ S, s' < s) (hup : ∀ s ∈ S, ∀ γ, s < γ → γ ∈ S) (g : Γ₀) :
    IsGLB S g ↔ φ g = realEndpoint φ S := by
  constructor
  · intro hg
    have hle : φ g ≤ realEndpoint φ S := le_realEndpoint hS fun s hs => hφ.monotone (hg.1 hs)
    refine le_antisymm hle (not_lt.mp fun hlt => ?_)
    have hgt : ∀ γ, g < γ → γ ∈ S := fun γ hγ => by
      by_contra hγS
      have hlow : γ ∈ lowerBounds S := fun s hs => by
        by_contra h
        exact hγS (hup s hs γ (not_le.mp h))
      exact (not_le.mpr hγ) (hg.2 hlow)
    by_cases hg0 : g = 0
    · subst hg0
      have he : 0 < realEndpoint φ S := by simpa using hlt
      obtain ⟨γ, hγ0, hγ⟩ := exists_ne_zero_lt hφ hS0 hS hmin he
      exact (not_le.mpr hγ) (realEndpoint_le (hgt γ (zero_lt_iff.mpr hγ0)))
    · have hφg := pos_of_strictMono hφ hg0
      obtain ⟨y, hy1, hyr⟩ := exists_one_lt_lt_of_isGLB hφ hS hmin hup hg hg0
        ((one_lt_div hφg).mpr hlt)
      have hgy : g < g * y := by
        apply hφ.lt_iff_lt.mp
        rw [map_mul]
        exact lt_mul_of_one_lt_right hφg hy1
      have hlt' : φ (g * y) < realEndpoint φ S := by
        rw [map_mul, mul_comm, ← lt_div_iff₀ hφg]
        exact hyr
      exact (not_le.mpr hlt') (realEndpoint_le (hgt _ hgy))
  · intro hg
    refine ⟨fun s hs => hφ.le_iff_le.mp (hg ▸ realEndpoint_le hs), fun h hh => ?_⟩
    by_contra hlt
    have hlt : g < h := not_le.mp hlt
    have : φ h ≤ realEndpoint φ S := le_realEndpoint hS fun s hs => hφ.monotone (hh hs)
    exact (not_le.mpr (hφ hlt)) (hg ▸ this)

end Endpoint

section Kaplansky

variable {K Ω Γ₀ Γ₁ : Type*} [Field K] [Field Ω] [Algebra K Ω] [LinearOrderedCommGroupWithZero Γ₀]
  [LinearOrderedCommGroupWithZero Γ₁]

/-- **Pseudo Cauchy sequences without a limit are of transcendental type.** For each pseudo Cauchy sequence `c` in `K` without a limit in `K` and each `f ∈ K[X]`, the values `v (f (c n))` are constant from some index on. By Theorem 3 of [Kap42] this holds for each algebraically maximal valued field. -/
def PseudoCauchyTranscendental (v : Valuation K Γ₀) : Prop :=
  ∀ c : ℕ → K, (∀ ρ σ τ : ℕ, ρ < σ → σ < τ → v (c τ - c σ) < v (c σ - c ρ)) →
    (∀ b : K, ¬ ∀ ρ σ : ℕ, ρ < σ → v (b - c ρ) = v (c σ - c ρ)) →
    ∀ f : K[X], ∃ N : ℕ, ∀ n : ℕ, N ≤ n → v (f.eval (c n)) = v (f.eval (c N))

/-- The hypothesis `Singularity.PseudoCauchyTranscendental` depends only on the equivalence class of the valuation. -/
theorem PseudoCauchyTranscendental.of_isEquiv {v : Valuation K Γ₀} {v' : Valuation K Γ₁}
    (h : v.IsEquiv v') (hK : PseudoCauchyTranscendental v') : PseudoCauchyTranscendental v := by
  have hlt : ∀ r s, v r < v s ↔ v' r < v' s := fun r s => by
    rw [← not_le, ← not_le, h s r]
  have heq : ∀ r s, v r = v s ↔ v' r = v' s := fun r s => by
    rw [le_antisymm_iff, le_antisymm_iff, h r s, h s r]
  intro c hc hno f
  obtain ⟨N, hN⟩ := hK c (fun ρ σ τ h1 h2 => (hlt _ _).mp (hc ρ σ τ h1 h2))
    (fun b hb => hno b fun ρ σ h' => (heq _ _).mpr (hb ρ σ h')) f
  exact ⟨N, fun n hn => (heq _ _).mpr (hN n hn)⟩

variable (u : Valuation Ω Γ₁)

/-- In a pseudo Cauchy sequence, `u (x σ - x ρ) = u (x (ρ + 1) - x ρ)` for `ρ < σ`. -/
theorem valuation_sub_eq_succ {x : ℕ → Ω}
    (hx : ∀ ρ σ τ : ℕ, ρ < σ → σ < τ → u (x τ - x σ) < u (x σ - x ρ)) {ρ σ : ℕ} (h : ρ < σ) :
    u (x σ - x ρ) = u (x (ρ + 1) - x ρ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
  clear h
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show ρ + (k + 1) + 1 = ρ + k + 1 + 1 by omega, ← sub_add_sub_cancel _ (x (ρ + k + 1)),
      Valuation.map_add_eq_of_lt_right _ (hx ρ (ρ + k + 1) (ρ + k + 1 + 1) (by omega) (by omega)),
      ih]

/-- **The dichotomy of Kaplansky**. Let `x` be a pseudo Cauchy sequence and `α ∈ Ω`. Either the values `u (x n - α)` are constant from some index on, or `α` is a limit of `x`. -/
theorem eventually_const_or_isLimit {x : ℕ → Ω}
    (hx : ∀ ρ σ τ : ℕ, ρ < σ → σ < τ → u (x τ - x σ) < u (x σ - x ρ)) (α : Ω) :
    (∃ N, ∀ n, N ≤ n → u (x n - α) = u (x N - α)) ∨
      ∀ ρ σ, ρ < σ → u (α - x ρ) = u (x σ - x ρ) := by
  by_cases h : ∀ n, u (x n - α) = u (x (n + 1) - x n)
  · right
    intro ρ σ hρσ
    rw [Valuation.map_sub_swap, h ρ, valuation_sub_eq_succ u hx hρσ]
  · left
    push Not at h
    obtain ⟨N, hN⟩ := h
    have key : ∀ M, u (x (M + 1) - x M) < u (x M - α) →
        ∀ n, M ≤ n → u (x n - α) = u (x M - α) := by
      intro M hM n hn
      rcases hn.eq_or_lt with rfl | hlt
      · rfl
      · rw [← sub_add_sub_cancel _ (x M), Valuation.map_add_eq_of_lt_right _
          (by rwa [valuation_sub_eq_succ u hx hlt])]
    rcases lt_or_gt_of_ne hN with hlt | hgt
    · have h1 : u (x (N + 1) - α) = u (x (N + 1) - x N) := by
        rw [← sub_add_sub_cancel _ (x N), Valuation.map_add_eq_of_lt_left _ hlt]
      refine ⟨N + 1, key (N + 1) ?_⟩
      rw [h1]
      exact hx N (N + 1) (N + 2) (by omega) (by omega)
    · exact ⟨N, key N hgt⟩

/-- **A best approximation of a limit is a limit**. If `α` is a limit of `x` and `u (α - b) ≤ u (α - x n)` for each `n`, then `b` is a limit of `x`. -/
theorem isLimit_of_le {x : ℕ → Ω}
    (hx : ∀ ρ σ τ : ℕ, ρ < σ → σ < τ → u (x τ - x σ) < u (x σ - x ρ)) {α b : Ω}
    (hα : ∀ ρ σ, ρ < σ → u (α - x ρ) = u (x σ - x ρ)) (hb : ∀ n, u (α - b) ≤ u (α - x n)) :
    ∀ ρ σ, ρ < σ → u (b - x ρ) = u (x σ - x ρ) := by
  intro ρ σ h
  have h1 : u (α - b) < u (α - x ρ) :=
    calc u (α - b) ≤ u (α - x (ρ + 1)) := hb _
      _ = u (x (ρ + 2) - x (ρ + 1)) := hα _ _ (by omega)
      _ < u (x (ρ + 1) - x ρ) := hx _ _ _ (by omega) (by omega)
      _ = u (α - x ρ) := (hα _ _ (by omega)).symm
  rw [show b - x ρ = (α - x ρ) - (α - b) by ring, Valuation.map_sub_eq_of_lt_left _ h1, hα ρ σ h]

/-- **Lemmas A2.5 and A2.6.** Let `Ω` be an algebraically closed field over `K` with a valuation `u`. Let each element of `Ω` that is algebraic over `K` have a best approximation in `K` (`hbest`, Lemma A2.4). Then each pseudo Cauchy sequence in `K` without a limit in `K` is of transcendental type for the restriction of `u` to `K`. -/
theorem pseudoCauchyTranscendental_comap [IsAlgClosed Ω]
    (hbest : ∀ α : Ω, IsAlgebraic K α →
      ∃ b : K, ∀ a : K, u (α - algebraMap K Ω b) ≤ u (α - algebraMap K Ω a)) :
    PseudoCauchyTranscendental (u.comap (algebraMap K Ω)) := by
  intro c hc hno f
  set x : ℕ → Ω := fun n => algebraMap K Ω (c n)
  have hx : ∀ ρ σ τ : ℕ, ρ < σ → σ < τ → u (x τ - x σ) < u (x σ - x ρ) := fun ρ σ τ h1 h2 => by
    simpa [Valuation.comap_apply, map_sub, x] using hc ρ σ τ h1 h2
  have hroot : ∀ α : Ω, IsAlgebraic K α → ∃ N, ∀ n, N ≤ n → u (x n - α) = u (x N - α) := by
    intro α hα
    rcases eventually_const_or_isLimit u hx α with h | h
    · exact h
    · exfalso
      obtain ⟨b, hb⟩ := hbest α hα
      apply hno b
      intro ρ σ hρσ
      have := isLimit_of_le u hx h (fun n => hb (c n)) ρ σ hρσ
      simpa [Valuation.comap_apply, map_sub, x] using this
  by_cases hf : f = 0
  · exact ⟨0, fun n _ => by simp [hf]⟩
  have hprod : ∀ s : Multiset Ω, (∀ α ∈ s, IsAlgebraic K α) → ∃ N, ∀ n, N ≤ n →
      (s.map fun α => u (x n - α)).prod = (s.map fun α => u (x N - α)).prod := by
    intro s
    induction s using Multiset.induction_on with
    | empty => exact fun _ => ⟨0, fun n _ => by simp⟩
    | cons α s ih =>
      intro hs
      obtain ⟨N₁, hN₁⟩ := hroot α (hs α (Multiset.mem_cons_self α s))
      obtain ⟨N₂, hN₂⟩ := ih fun β hβ => hs β (Multiset.mem_cons_of_mem hβ)
      refine ⟨max N₁ N₂, fun n hn => ?_⟩
      simp only [Multiset.map_cons, Multiset.prod_cons]
      rw [hN₁ n (le_of_max_le_left hn), hN₁ (max N₁ N₂) (le_max_left _ _),
        hN₂ n (le_of_max_le_right hn), hN₂ (max N₁ N₂) (le_max_right _ _)]
  have hval : ∀ n, u.comap (algebraMap K Ω) (f.eval (c n)) =
      u (f.map (algebraMap K Ω)).leadingCoeff *
        ((f.map (algebraMap K Ω)).roots.map fun α => u (x n - α)).prod := by
    intro n
    rw [Valuation.comap_apply, ← eval₂_hom, ← eval_map,
      (IsAlgClosed.splits (f.map (algebraMap K Ω))).eval_eq_prod_roots, map_mul,
      map_multiset_prod, Multiset.map_map]
    rfl
  have halg : ∀ α ∈ (f.map (algebraMap K Ω)).roots, IsAlgebraic K α := fun α hα =>
    ⟨f, hf, by
      rw [mem_roots_map_of_injective (algebraMap K Ω).injective hf] at hα
      rwa [aeval_def]⟩
  obtain ⟨N, hN⟩ := hprod _ halg
  exact ⟨N, fun n hn => by rw [hval, hval, hN n hn]⟩

end Kaplansky

section T1

variable {K F : Type*} [Field K] [Field F] [Algebra K F] {W : ValuationSubring F}
  {v : Valuation K W.ValueGroup} {t : F}

/-- The value `0` is not a distance of `t ∉ K` from `K`. -/
theorem zero_not_mem_range_valuation_sub (ht : t ∉ Set.range (algebraMap K F)) :
    (0 : W.ValueGroup) ∉ Set.range fun a : K => W.valuation (t - algebraMap K F a) := by
  rintro ⟨a, ha⟩
  exact ht ⟨a, (sub_eq_zero.mp ((Valuation.zero_iff _).mp ha)).symm⟩

namespace ImmediateOver

variable (hL : ImmediateOver v W.valuation) (ht : t ∉ Set.range (algebraMap K F))
include hL ht

/-- The values `w (t - a)` have no minimum. -/
theorem range_valuation_sub_noMin :
    ∀ s ∈ Set.range (fun a : K => W.valuation (t - algebraMap K F a)),
      ∃ s' ∈ Set.range (fun a : K => W.valuation (t - algebraMap K F a)), s' < s := by
  rintro _ ⟨a, rfl⟩
  obtain ⟨a', h⟩ := hL.exists_valuation_sub_lt ht a
  exact ⟨_, ⟨a', rfl⟩, h⟩

omit ht in
/-- The values `w (t - a)` contain each value above one of them. -/
theorem range_valuation_sub_up :
    ∀ s ∈ Set.range (fun a : K => W.valuation (t - algebraMap K F a)), ∀ γ, s < γ →
      γ ∈ Set.range (fun a : K => W.valuation (t - algebraMap K F a)) := by
  rintro _ ⟨a, rfl⟩ γ hγ
  obtain ⟨y, rfl⟩ := W.valuation_surjective γ
  have hy : y ≠ 0 := by
    rintro rfl
    simp at hγ
  exact hL.exists_valuation_sub_eq hy hγ

/-- **The approximation sequence** (A2.2 and A2.3). Let `F` be immediate over `K`, let `t ∉ K`, and let the value group be `MulArchimedean`. Then there is a pseudo Cauchy sequence `c` in `K` with the limit `t`, whose values `w (t - c n)` decrease strictly and are cofinal in the values `w (t - a)`, and which has no limit in `K`. -/
theorem exists_pseudoLimit [MulArchimedean W.ValueGroup] :
    ∃ c : ℕ → K, IsPseudoCauchySeq W (fun n => algebraMap K F (c n)) ∧
      IsPseudoLimit W (fun n => algebraMap K F (c n)) t ∧
      StrictAnti (fun n => W.valuation (t - algebraMap K F (c n))) ∧
      (∀ a : K, ∃ n, W.valuation (t - algebraMap K F (c n)) < W.valuation (t - algebraMap K F a)) ∧
      ∀ b : K, ¬ IsPseudoLimit W (fun n => algebraMap K F (c n)) (algebraMap K F b) := by
  obtain ⟨φ, hφ⟩ := exists_strictMono_nnreal W.ValueGroup
  set S := Set.range fun a : K => W.valuation (t - algebraMap K F a)
  have hS : S.Nonempty := ⟨_, 0, rfl⟩
  have hd : ∀ n : ℕ, ∃ a : K,
      φ (W.valuation (t - algebraMap K F a)) < realEndpoint φ S + 1 / ((n : ℝ≥0) + 1) := by
    intro n
    have hlt : sInf (φ '' S) < realEndpoint φ S + 1 / ((n : ℝ≥0) + 1) :=
      lt_add_of_pos_right _ (by positivity)
    obtain ⟨_, ⟨_, ⟨a, rfl⟩, rfl⟩, h⟩ := exists_lt_of_csInf_lt (hS.image φ) hlt
    exact ⟨a, h⟩
  choose d hd using hd
  obtain ⟨c, hc, hcd⟩ := exists_strictAnti_le (fun a : K => W.valuation (t - algebraMap K F a))
    (hL.exists_valuation_sub_lt ht) d
  have hcof : ∀ a : K, ∃ n, W.valuation (t - algebraMap K F (c n)) <
      W.valuation (t - algebraMap K F a) := by
    intro a
    have he : realEndpoint φ S < φ (W.valuation (t - algebraMap K F a)) :=
      realEndpoint_lt hφ (hL.range_valuation_sub_noMin ht) ⟨a, rfl⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (tsub_pos_of_lt he)
    have hdn : φ (W.valuation (t - algebraMap K F (d n))) <
        φ (W.valuation (t - algebraMap K F a)) :=
      (hd n).trans (lt_tsub_iff_left.mp hn)
    exact ⟨n + 1, (hc (Nat.lt_succ_self n)).trans_le ((hcd n).trans (hφ.lt_iff_lt.mp hdn).le)⟩
  exact ⟨c, isPseudoCauchySeq_of_strictAnti hc, isPseudoLimit_of_strictAnti hc, hc, hcof,
    not_isPseudoLimit_of_cofinal hc hcof⟩

/-- **The approximation type** (Lemma A2). Let `F` be immediate over `K`, let `t ∉ K`, let the value group be `MulArchimedean`, and let each pseudo Cauchy sequence in `K` without a limit in `K` be of transcendental type. Then `t` is the limit of a pseudo Cauchy sequence `c` in `K` of transcendental type, and the values `w (t - c n)` are cofinal in the values `w (t - a)`. -/
theorem exists_isTranscendentalPseudoLimit [MulArchimedean W.ValueGroup]
    (hK : PseudoCauchyTranscendental v) :
    ∃ c : ℕ → K, IsTranscendentalPseudoLimit W c t ∧
      ∀ a : K, ∃ n, W.valuation (t - algebraMap K F (c n)) < W.valuation (t - algebraMap K F a) := by
  obtain ⟨c, hPC, hPL, -, hcof, hno⟩ := hL.exists_pseudoLimit ht
  have hv : ∀ x : K, W.valuation (algebraMap K F x) = v x := hL.valuation_algebraMap
  refine ⟨c, ⟨hPC, hPL, fun f => ?_⟩, hcof⟩
  obtain ⟨N, hN⟩ := hK c
    (fun ρ σ τ h1 h2 => by simpa only [← map_sub, hv] using hPC ρ σ τ h1 h2)
    (fun b hb => hno b fun ρ σ h => by simpa only [← map_sub, hv] using hb ρ σ h) f
  exact ⟨N, fun n hn => by simpa only [hv] using hN n hn⟩

/-- **The approximation type from best approximations** (Lemmas A2.4 to A2.6). Let `F` be immediate over `K`, let `t ∉ K`, and let the value group be `MulArchimedean`. Let `v` be equivalent to the restriction of a valuation `u` on an algebraically closed field `Ω` over `K`, and let each element of `Ω` algebraic over `K` have a best approximation in `K`. Then `t` is the limit of a pseudo Cauchy sequence in `K` of transcendental type. -/
theorem exists_isTranscendentalPseudoLimit_of_best [MulArchimedean W.ValueGroup] {Ω Γ₁ : Type*}
    [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [LinearOrderedCommGroupWithZero Γ₁]
    (u : Valuation Ω Γ₁) (hu : v.IsEquiv (u.comap (algebraMap K Ω)))
    (hbest : ∀ α : Ω, IsAlgebraic K α →
      ∃ b : K, ∀ a : K, u (α - algebraMap K Ω b) ≤ u (α - algebraMap K Ω a)) :
    ∃ c : ℕ → K, IsTranscendentalPseudoLimit W c t ∧
      ∀ a : K, ∃ n, W.valuation (t - algebraMap K F (c n)) < W.valuation (t - algebraMap K F a) :=
  hL.exists_isTranscendentalPseudoLimit ht
    ((pseudoCauchyTranscendental_comap u hbest).of_isEquiv hu)

variable {φ : W.ValueGroup →*₀ ℝ≥0} (hφ : StrictMono φ)
include hφ

/-- **The real endpoint is not attained.** -/
theorem realEndpoint_lt_valuation_sub (a : K) :
    realEndpoint φ (Set.range fun a : K => W.valuation (t - algebraMap K F a)) <
      φ (W.valuation (t - algebraMap K F a)) :=
  realEndpoint_lt hφ (hL.range_valuation_sub_noMin ht) ⟨a, rfl⟩

/-- **The endpoint in the value group.** A value `g` is the greatest lower bound of the values `w (t - a)` if and only if `φ g` is the real endpoint. -/
theorem isGLB_iff (g : W.ValueGroup) :
    IsGLB (Set.range fun a : K => W.valuation (t - algebraMap K F a)) g ↔
      φ g = realEndpoint φ (Set.range fun a : K => W.valuation (t - algebraMap K F a)) :=
  isGLB_iff_eq_realEndpoint hφ (zero_not_mem_range_valuation_sub ht) ⟨_, 0, rfl⟩
    (hL.range_valuation_sub_noMin ht) hL.range_valuation_sub_up g

/-- **The hypothesis `hℓ` of `Singularity.Valuation.T1DistanceLink`.** A nonzero `ℓ` with `ℓ ≤ w (t - a)` for each `a ∈ K` exists if and only if the real endpoint is not `0`, that is, if and only if the distance of `t` from `K` is finite. -/
theorem exists_lowerBound_iff :
    (∃ ℓ : W.ValueGroup, ℓ ≠ 0 ∧ ∀ a : K, ℓ ≤ W.valuation (t - algebraMap K F a)) ↔
      realEndpoint φ (Set.range fun a : K => W.valuation (t - algebraMap K F a)) ≠ 0 := by
  rw [← exists_lowerBound_iff_realEndpoint_ne_zero hφ (zero_not_mem_range_valuation_sub ht)
    ⟨_, 0, rfl⟩ (hL.range_valuation_sub_noMin ht)]
  simp only [Set.forall_mem_range]

/-- **The hypothesis `hglb` of `Singularity.Valuation.T1TieLink`.** An element `Λ ≠ 0` such that `w Λ` is the greatest lower bound of the values `w (t - a)` exists if and only if the real endpoint is not `0` and is the image of a value. -/
theorem exists_isGLB_iff :
    (∃ Λ : F, Λ ≠ 0 ∧
        IsGLB (Set.range fun a : K => W.valuation (t - algebraMap K F a)) (W.valuation Λ)) ↔
      realEndpoint φ (Set.range fun a : K => W.valuation (t - algebraMap K F a)) ≠ 0 ∧
        realEndpoint φ (Set.range fun a : K => W.valuation (t - algebraMap K F a)) ∈
          Set.range φ := by
  constructor
  · rintro ⟨Λ, hΛ, hglb⟩
    have h := (hL.isGLB_iff ht hφ _).mp hglb
    refine ⟨?_, _, h⟩
    rw [← h]
    exact (pos_of_strictMono hφ ((Valuation.ne_zero_iff _).mpr hΛ)).ne'
  · rintro ⟨he, g, hg⟩
    obtain ⟨Λ, rfl⟩ := W.valuation_surjective g
    refine ⟨Λ, ?_, (hL.isGLB_iff ht hφ _).mpr hg⟩
    rintro rfl
    rw [map_zero, map_zero] at hg
    exact he hg.symm

end ImmediateOver

/-- **The form of `T1TieLink` gives the form of `T1DistanceLink`.** If `w Λ` is the greatest lower bound of the values `w (t - a)`, then `ℓ = w Λ` satisfies the hypothesis `hℓ`. -/
theorem le_valuation_sub_of_isGLB {ℓ : W.ValueGroup}
    (h : IsGLB (Set.range fun a : K => W.valuation (t - algebraMap K F a)) ℓ) (a : K) :
    ℓ ≤ W.valuation (t - algebraMap K F a) :=
  h.1 ⟨a, rfl⟩

/-- **The real endpoint exists** (the corrected endpoint). Let `F` be immediate over `K`, let `t ∉ K`, and let the value group be `MulArchimedean`. Then there is an order embedding `φ` of the value group with zero into `ℝ≥0`, and the real endpoint is the greatest lower bound of the real values `φ (w (t - a))`. It is not attained. -/
theorem ImmediateOver.exists_realEndpoint [MulArchimedean W.ValueGroup]
    (hL : ImmediateOver v W.valuation) (ht : t ∉ Set.range (algebraMap K F)) :
    ∃ φ : W.ValueGroup →*₀ ℝ≥0, StrictMono φ ∧
      IsGLB (φ '' Set.range fun a : K => W.valuation (t - algebraMap K F a))
        (realEndpoint φ (Set.range fun a : K => W.valuation (t - algebraMap K F a))) ∧
      ∀ a : K, realEndpoint φ (Set.range fun a : K => W.valuation (t - algebraMap K F a)) <
        φ (W.valuation (t - algebraMap K F a)) := by
  obtain ⟨φ, hφ⟩ := exists_strictMono_nnreal W.ValueGroup
  exact ⟨φ, hφ, isGLB_realEndpoint ⟨_, 0, rfl⟩, hL.realEndpoint_lt_valuation_sub ht hφ⟩

end T1

end Singularity
