/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.ArtinSchreierDistance
import Singularity.Valuation.T1ApproximationType
import Singularity.Valuation.TranscendentalDistance

/-!
# The distance kernel of Target T2

This file is part of the Lean work on Target T2 (milestone HR2.1, issue #580). It proves the items K2, K3 and K4 of the kernel of the proof of T2 over a general valued field `K`. In T2 the field `K` is the union base `B`. The proofs do not use the finite generation of the value group, and they do not use a monomial base.

The handbook statements are Volume 9, Proposition 4.2.41 (1) (K2, no algebraic element at the distance), Lemma 4.2.26 (K3, the distance of a polynomial value) and Lemma 4.2.34 (K4, the exact Artin-Schreier distance), read over a union base as in Proposition 5.3.3. The research notes on T2 and T3 give the same three statements in Part II, Sections 7 and 9, and in Part III, Lemma B.

The valuations are multiplicative, as in the other files of the repository. A large additive value is a small multiplicative value. The distance `λ = dist(t, K)` need not be a value, so the results are in cut form. The additive statement `v(t - α) < λ` is the statement `∃ b : K, w(t - b) < w(t - α)`: some element of `K` is nearer to `t` than `α`. The additive statement `dist(g, K) = p dist(θ, K)` is the statement that for each `s`, some `a ∈ K` has `w(g - a) < s` if and only if some `b ∈ K` has `w(θ - b) ^ p < s`.

## Main results

* `Singularity.exists_valuation_sub_lt_of_forall_le`: K2 in the form of the notes. If the distance of `t` from `K` is not attained and `α` has a best approximation in `K`, then some `b ∈ K` has `w(t - b) < w(t - α)`.
* `Singularity.exists_valuation_sub_lt_of_isAlgebraic_of_bestApprox`: K2 over a defectless base. If each element of `F` that is algebraic over `K` has a best approximation in `K`, then each such element is farther from `t` than some element of `K`. So `t` is transcendental over `K` (`Singularity.transcendental_of_bestApprox`).
* `Singularity.IsTranscendentalPseudoLimit.exists_valuation_sub_lt_of_isAlgebraic`: K2 for a limit of a pseudo Cauchy sequence `c` of transcendental type. For each `α ∈ F` algebraic over `K` there is `n` with `w(t - c n) < w(t - α)`.
* `Singularity.ImmediateOver.exists_valuation_sub_lt_iff_taylorMax`: K3 over a general base. Let `F` be immediate over `K` with a value group of rank one, let `t ∈ F` be outside `K`, and let each algebraic element of an algebraically closed valued field `Ω` over `K` have a best approximation in `K`. Then for each nonconstant `f ∈ K[X]` the distance of `f(t)` from `K` is `min_{j ≥ 1} (β_j + jλ)`, in cut form, and it is not attained (`Singularity.ImmediateOver.exists_valuation_sub_lt_valuation_sub_of_bestApprox`).
* `Singularity.valuation_sub_artinSchreier_eq_pow`: if `℘(θ) = g` and `w(θ - b) > 1`, then `w(g - ℘(b)) = w(θ - b) ^ p`.
* `Singularity.exists_valuation_sub_lt_iff_artinSchreier`: K4. Let `℘(θ) = g`, let `w(θ - b) > 1` for each `b ∈ K`, let `F` contain a root of `X ^ p - X - a` for each `a ∈ K`, and let K2 hold for `θ`. Then `dist(g, K) = p dist(θ, K)` in cut form. Also each value `w(g - a)` is larger than `1` and larger than some `w(θ - b) ^ p` (`Singularity.exists_valuation_pow_lt_of_artinSchreier`), so the distance of `g` is finite, at most `0` and not attained.
* `Singularity.exists_valuation_sub_lt_iff_artinSchreier_of_bestApprox`: Lemma B of the notes. K4 with K2 from the best approximations, and with the bound `w(θ - b) > 1` from an intermediate field `N` in which each element of value at most `1` is in `℘(N)` and which does not contain `θ` (`Singularity.one_lt_valuation_sub_of_artinSchreierClosed`).
* `Singularity.IsTranscendentalPseudoLimit.exists_valuation_sub_lt_iff_artinSchreier`: K4 for a limit `θ` of a pseudo Cauchy sequence of transcendental type.

## The proof

K2. Assume that `w(t - α) ≤ w(t - b)` for each `b ∈ K`, and let `b₀` be a best approximation of `α`. The distance of `t` is not attained, so some `b'` has `w(t - b') < w(t - b₀)`. Then `w(t - α) < w(t - b₀)`, so `w(α - b₀) = w(t - b₀)`, and `w(α - b') ≤ max(w(t - b'), w(t - α)) = w(t - b') < w(α - b₀)`. This contradicts the choice of `b₀`. For a pseudo Cauchy sequence of transcendental type, the same assumption makes `α` a limit of the sequence. Then `α` is transcendental over `K` (`Singularity.IsTranscendentalPseudoLimit.transcendental`), which is false.

K3. The approximation sequence of `Singularity.ImmediateOver.exists_isTranscendentalPseudoLimit_of_best` is of transcendental type, and `Singularity.IsTranscendentalPseudoLimit.exists_valuation_sub_lt_iff` gives the distance of `f(t)`. Both results are already stated for a general field `K`.

K4. In characteristic `p`, `℘(θ - b) = g - ℘(b)`, and `w(z ^ p - z) = w(z) ^ p` if `w(z) > 1`. This gives one direction. For the other direction, let `a ∈ K` and let `α ∈ F` be a root of `X ^ p - X - a`. The element `α` is algebraic over `K`, so K2 gives `b ∈ K` with `w(θ - b) < w(θ - α)`. Then `w(θ - α) > 1`, so `w(g - a) = w(℘(θ - α)) = w(θ - α) ^ p > w(θ - b) ^ p`. The proof does not use a Hahn field.

## What is not proved

* The best approximation of the algebraic elements (K1, the union base is defectless) is a hypothesis. `Singularity.exists_forall_valuation_sub_le_of_card_mul_finrank_eq` proves it for one finite extension with `e f = n`, and `Singularity.exists_bestApprox_of_isAlgebraicallyMaximalIn` proves it for an algebraically maximal field. This file does not prove that the union base is defectless.
* The roots of the polynomials `X ^ p - X - a` are taken in the same field `F` as `θ`. In the notes `F` is an algebraic closure of `N(θ)` with the unique extension of the valuation. This file does not construct `F`.
* The statement that each element of value at most `1` of `N` is in `℘(N)` is a hypothesis. It holds for a henselian field with an algebraically closed residue field (Volume 9, Lemma 4.2.19 of the handbook).
* The distance is not defined as an element of an ordered set. The results are stated for the cuts.
* Target T2 is not proved here. This file proves three items of its kernel. Local uniformization in characteristic `p` in dimension 4 or more is open, and this file does not prove it.

## References

* The handbook, Volume 9, Section 4.2 (Lemmas 4.2.26 and 4.2.34, Proposition 4.2.41) and Section 5.3 (Proposition 5.3.3).
* I. Kaplansky, Maximal fields with valuations, Duke Math. J. 9 (1942).
* F.-V. Kuhlmann, A classification of Artin-Schreier defect extensions and characterizations of defectless fields, Illinois J. Math. 54 (2010).
-/

open Polynomial

namespace Singularity

section BestApproximation

variable {K F Γ₀ : Type*} [Field K] [Field F] [Algebra K F] [LinearOrderedCommGroupWithZero Γ₀]

/-- **K2, the best approximation of an algebraic element.** Let the distance of `t` from `K` be not attained: for each `b ∈ K` some `b' ∈ K` has `w(t - b') < w(t - b)`. Let `b₀ ∈ K` be a best approximation of `α`: `w(α - b₀) ≤ w(α - b)` for each `b ∈ K`. Then some `b ∈ K` has `w(t - b) < w(t - α)`. In additive notation, `v(t - α) < dist(t, K)`. -/
theorem exists_valuation_sub_lt_of_forall_le (w : Valuation F Γ₀) {t α : F}
    (hnot : ∀ b : K, ∃ b' : K, w (t - algebraMap K F b') < w (t - algebraMap K F b)) {b₀ : K}
    (hb₀ : ∀ b : K, w (α - algebraMap K F b₀) ≤ w (α - algebraMap K F b)) :
    ∃ b : K, w (t - algebraMap K F b) < w (t - α) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨b', hb'⟩ := hnot b₀
  have h1 : w (t - α) < w (t - algebraMap K F b₀) := lt_of_le_of_lt (hcon b') hb'
  have h2 : w (α - algebraMap K F b₀) = w (t - algebraMap K F b₀) := by
    rw [show α - algebraMap K F b₀ = (t - algebraMap K F b₀) - (t - α) by ring,
      Valuation.map_sub_eq_of_lt_left _ h1]
  have h3 : w (α - algebraMap K F b') ≤ w (t - algebraMap K F b') := by
    rw [show α - algebraMap K F b' = (t - algebraMap K F b') - (t - α) by ring]
    exact (Valuation.map_sub _ _ _).trans (max_le le_rfl (hcon b'))
  have h4 := hb₀ b'
  rw [h2] at h4
  exact absurd (h4.trans h3) (not_le.mpr hb')

/-- **K2 over a defectless base.** Let the distance of `t` from `K` be not attained, and let each element of `F` that is algebraic over `K` have a best approximation in `K`. Then for each `α ∈ F` algebraic over `K` some `b ∈ K` has `w(t - b) < w(t - α)`. -/
theorem exists_valuation_sub_lt_of_isAlgebraic_of_bestApprox (w : Valuation F Γ₀) {t : F}
    (hnot : ∀ b : K, ∃ b' : K, w (t - algebraMap K F b') < w (t - algebraMap K F b))
    (hbest : ∀ α : F, IsAlgebraic K α →
      ∃ b₀ : K, ∀ b : K, w (α - algebraMap K F b₀) ≤ w (α - algebraMap K F b))
    {α : F} (hα : IsAlgebraic K α) : ∃ b : K, w (t - algebraMap K F b) < w (t - α) :=
  let ⟨_, hb₀⟩ := hbest α hα
  exists_valuation_sub_lt_of_forall_le w hnot hb₀

/-- Under the hypotheses of `Singularity.exists_valuation_sub_lt_of_isAlgebraic_of_bestApprox`, the element `t` is transcendental over `K`. -/
theorem transcendental_of_bestApprox (w : Valuation F Γ₀) {t : F}
    (hnot : ∀ b : K, ∃ b' : K, w (t - algebraMap K F b') < w (t - algebraMap K F b))
    (hbest : ∀ α : F, IsAlgebraic K α →
      ∃ b₀ : K, ∀ b : K, w (α - algebraMap K F b₀) ≤ w (α - algebraMap K F b)) :
    Transcendental K t := fun ht => by
  obtain ⟨b, hb⟩ := exists_valuation_sub_lt_of_isAlgebraic_of_bestApprox w hnot hbest ht
  rw [sub_self, map_zero] at hb
  exact not_lt.mpr zero_le hb

end BestApproximation

section PseudoLimit

variable {K F : Type*} [Field K] [Field F] [Algebra K F] {W : ValuationSubring F} {t : F}
  {c : ℕ → K}

namespace IsTranscendentalPseudoLimit

/-- **K2 for a limit of transcendental type.** Let `t` be a limit of a pseudo Cauchy sequence `c` in `K` of transcendental type, and let `α ∈ F` be algebraic over `K`. Then there is `n` with `w(t - c n) < w(t - α)`. In additive notation, `v(t - α) < dist(t, K)`. -/
theorem exists_valuation_sub_lt_of_isAlgebraic (h : IsTranscendentalPseudoLimit W c t) {α : F}
    (hα : IsAlgebraic K α) :
    ∃ n, W.valuation (t - algebraMap K F (c n)) < W.valuation (t - α) := by
  by_contra hcon
  push Not at hcon
  have hPL : IsPseudoLimit W (fun n => algebraMap K F (c n)) α := by
    intro ρ σ hρσ
    have h1 : W.valuation (t - α) < W.valuation (t - algebraMap K F (c ρ)) :=
      lt_of_le_of_lt (hcon (ρ + 1)) (h.strictAnti (Nat.lt_succ_self ρ))
    show W.valuation (α - algebraMap K F (c ρ)) =
      W.valuation (algebraMap K F (c σ) - algebraMap K F (c ρ))
    rw [show α - algebraMap K F (c ρ) = (t - algebraMap K F (c ρ)) - (t - α) by ring,
      Valuation.map_sub_eq_of_lt_left _ h1]
    exact h.pseudoLimit ρ σ hρσ
  exact transcendental ⟨h.pseudoCauchy, hPL, h.transcendentalType⟩ hα

/-- **K2 for a limit of transcendental type**, with an element of `K`. For each `α ∈ F` algebraic over `K` some `b ∈ K` has `w(t - b) < w(t - α)`. -/
theorem exists_valuation_sub_lt_valuation_sub_of_isAlgebraic
    (h : IsTranscendentalPseudoLimit W c t) {α : F} (hα : IsAlgebraic K α) :
    ∃ b : K, W.valuation (t - algebraMap K F b) < W.valuation (t - α) :=
  let ⟨n, hn⟩ := h.exists_valuation_sub_lt_of_isAlgebraic hα
  ⟨c n, hn⟩

end IsTranscendentalPseudoLimit

end PseudoLimit

section PolynomialValue

variable {K F : Type*} [Field K] [Field F] [Algebra K F] {W : ValuationSubring F}
  {v : Valuation K W.ValueGroup} {t : F}

namespace ImmediateOver

variable (hL : ImmediateOver v W.valuation) (ht : t ∉ Set.range (algebraMap K F))
  [MulArchimedean W.ValueGroup] {Ω Γ₁ : Type*} [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
  [LinearOrderedCommGroupWithZero Γ₁] (u : Valuation Ω Γ₁)
  (hu : v.IsEquiv (u.comap (algebraMap K Ω)))
  (hbest : ∀ α : Ω, IsAlgebraic K α →
    ∃ b : K, ∀ a : K, u (α - algebraMap K Ω b) ≤ u (α - algebraMap K Ω a))
include hL ht hu hbest

/-- **K3, the distance of a polynomial value, over a general base.** Let `F` be immediate over `K`, with a value group of rank one, and let `t ∈ F` be outside `K`. Let `v` be equivalent to the restriction of a valuation `u` of an algebraically closed field `Ω` over `K`, and let each element of `Ω` algebraic over `K` have a best approximation in `K`. Let `f ∈ K[X]` have degree at least `1`. Then for each `r`, some `b ∈ K` has `w(f(t) - b) < r` if and only if some `a ∈ K` has `taylorMax W t f (w(t - a)) < r`. In additive notation, `dist(f(t), K) = min_{j ≥ 1} (β_j + jλ)` with `β_j = v(f_j(t))` and `λ = dist(t, K)`. -/
theorem exists_valuation_sub_lt_iff_taylorMax (f : K[X]) (hf : 0 < f.natDegree)
    (r : W.ValueGroup) :
    (∃ b : K, W.valuation (aeval t f - algebraMap K F b) < r) ↔
      ∃ a : K, taylorMax W t f (W.valuation (t - algebraMap K F a)) < r :=
  let ⟨_, hc, _⟩ := hL.exists_isTranscendentalPseudoLimit_of_best ht u hu hbest
  hc.exists_valuation_sub_lt_iff f hf r

/-- **K3, the distance is not attained.** Under the hypotheses of `Singularity.ImmediateOver.exists_valuation_sub_lt_iff_taylorMax`, for each `b ∈ K` some `b' ∈ K` has `w(f(t) - b') < w(f(t) - b)`. -/
theorem exists_valuation_sub_lt_valuation_sub_of_bestApprox (f : K[X]) (hf : 0 < f.natDegree)
    (b : K) : ∃ b' : K, W.valuation (aeval t f - algebraMap K F b') <
      W.valuation (aeval t f - algebraMap K F b) :=
  let ⟨_, hc, _⟩ := hL.exists_isTranscendentalPseudoLimit_of_best ht u hu hbest
  hc.exists_valuation_sub_lt_valuation_sub f hf b

/-- **K3, the exact value near the endpoint.** Under the hypotheses of `Singularity.ImmediateOver.exists_valuation_sub_lt_iff_taylorMax`, there are `a₀ ∈ K` and an index `1 ≤ k ≤ deg f` with `w(f_k(t)) ≠ 0` such that for each `a ∈ K` nearer to `t` than `a₀`, the term of index `k` is strictly the largest Taylor term and `w(f(t) - f(a)) = w(f_k(t)) * w(t - a) ^ k = taylorMax W t f (w(t - a))`. -/
theorem exists_dominant_index_of_bestApprox (f : K[X]) (hf : 0 < f.natDegree) :
    ∃ a₀ : K, ∃ k ∈ Finset.Icc 1 f.natDegree, W.valuation (aeval t (hasseDeriv k f)) ≠ 0 ∧
      ∀ a : K, W.valuation (t - algebraMap K F a) < W.valuation (t - algebraMap K F a₀) →
        (∀ j ∈ Finset.Icc 1 f.natDegree, j ≠ k →
          W.valuation (aeval t (hasseDeriv j f)) * W.valuation (t - algebraMap K F a) ^ j <
            W.valuation (aeval t (hasseDeriv k f)) * W.valuation (t - algebraMap K F a) ^ k) ∧
        W.valuation (aeval t f - algebraMap K F (f.eval a)) =
          W.valuation (aeval t (hasseDeriv k f)) * W.valuation (t - algebraMap K F a) ^ k ∧
        taylorMax W t f (W.valuation (t - algebraMap K F a)) =
          W.valuation (aeval t (hasseDeriv k f)) * W.valuation (t - algebraMap K F a) ^ k :=
  let ⟨_, hc, _⟩ := hL.exists_isTranscendentalPseudoLimit_of_best ht u hu hbest
  hc.exists_dominant_index f hf

end ImmediateOver

end PolynomialValue

section ArtinSchreier

variable {K F Γ₀ : Type*} [Field K] [Field F] [Algebra K F] [LinearOrderedCommGroupWithZero Γ₀]
  {p : ℕ} [Fact p.Prime] [CharP F p]

omit [CharP F p] in
/-- A root of `X ^ p - X - a` with `a ∈ K` is algebraic over `K`. -/
theorem isAlgebraic_of_pow_sub_self_eq {α : F} {a : K} (hα : α ^ p - α = algebraMap K F a) :
    IsAlgebraic K α := by
  have hm : (X ^ p - (X + C a) : K[X]).Monic :=
    monic_X_pow_sub (by rw [degree_X_add_C]; exact_mod_cast (Fact.out : p.Prime).one_lt)
  refine ⟨X ^ p - (X + C a), hm.ne_zero, ?_⟩
  rw [map_sub, map_add, map_pow, aeval_X, aeval_C, ← hα]
  ring

/-- **The value of an Artin-Schreier translate.** If `θ ^ p - θ = g` and `w(θ - b) > 1`, then `w(g - ℘(b)) = w(θ - b) ^ p`, where `℘(b) = b ^ p - b`. -/
theorem valuation_sub_artinSchreier_eq_pow (w : Valuation F Γ₀) {θ g : F} (hθ : θ ^ p - θ = g)
    {b : K} (hb : 1 < w (θ - algebraMap K F b)) :
    w (g - algebraMap K F (b ^ p - b)) = w (θ - algebraMap K F b) ^ p := by
  have h : (θ - algebraMap K F b) ^ p - (θ - algebraMap K F b) =
      g - algebraMap K F (b ^ p - b) := by
    rw [sub_pow_char, ← hθ, map_sub, map_pow]
    ring
  rw [← h, valuation_pow_sub_self_of_one_lt w (Fact.out : p.Prime).two_le hb]

/-- **The reverse inequality of K4.** Let `θ ^ p - θ = g`, let `w(θ - b) > 1` for each `b ∈ K`, let `F` contain a root of `X ^ p - X - a` for each `a ∈ K`, and let each `α ∈ F` algebraic over `K` be farther from `θ` than some element of `K` (K2). Then for each `a ∈ K` some `b ∈ K` has `w(θ - b) ^ p < w(g - a)`. -/
theorem exists_valuation_pow_lt_of_artinSchreier (w : Valuation F Γ₀) {θ g : F}
    (hθ : θ ^ p - θ = g) (hfar : ∀ b : K, 1 < w (θ - algebraMap K F b))
    (hroot : ∀ a : K, ∃ α : F, α ^ p - α = algebraMap K F a)
    (hsep : ∀ α : F, IsAlgebraic K α → ∃ b : K, w (θ - algebraMap K F b) < w (θ - α)) (a : K) :
    ∃ b : K, w (θ - algebraMap K F b) ^ p < w (g - algebraMap K F a) := by
  obtain ⟨α, hα⟩ := hroot a
  obtain ⟨b, hb⟩ := hsep α (isAlgebraic_of_pow_sub_self_eq hα)
  have h1 : 1 < w (θ - α) := (hfar b).trans hb
  have h2 : (θ - α) ^ p - (θ - α) = g - algebraMap K F a := by
    rw [sub_pow_char, ← hθ, ← hα]
    ring
  refine ⟨b, ?_⟩
  rw [← h2, valuation_pow_sub_self_of_one_lt w (Fact.out : p.Prime).two_le h1]
  exact pow_lt_pow_left₀ hb zero_le (Fact.out : p.Prime).ne_zero

/-- **K4, the exact Artin-Schreier distance.** Under the hypotheses of `Singularity.exists_valuation_pow_lt_of_artinSchreier`, for each `s`, some `a ∈ K` has `w(g - a) < s` if and only if some `b ∈ K` has `w(θ - b) ^ p < s`. In additive notation, `dist(g, K) = p dist(θ, K)`, that is `μ = pτ`. -/
theorem exists_valuation_sub_lt_iff_artinSchreier (w : Valuation F Γ₀) {θ g : F}
    (hθ : θ ^ p - θ = g) (hfar : ∀ b : K, 1 < w (θ - algebraMap K F b))
    (hroot : ∀ a : K, ∃ α : F, α ^ p - α = algebraMap K F a)
    (hsep : ∀ α : F, IsAlgebraic K α → ∃ b : K, w (θ - algebraMap K F b) < w (θ - α))
    (s : Γ₀) :
    (∃ a : K, w (g - algebraMap K F a) < s) ↔ ∃ b : K, w (θ - algebraMap K F b) ^ p < s := by
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨b, hb⟩ := exists_valuation_pow_lt_of_artinSchreier w hθ hfar hroot hsep a
    exact ⟨b, hb.trans ha⟩
  · rintro ⟨b, hb⟩
    exact ⟨b ^ p - b, by rwa [valuation_sub_artinSchreier_eq_pow w hθ (hfar b)]⟩

/-- **The distance of `g` is finite and at most `0`.** Under the hypotheses of `Singularity.exists_valuation_pow_lt_of_artinSchreier`, `w(g - a) > 1` for each `a ∈ K`. -/
theorem one_lt_valuation_sub_of_artinSchreier (w : Valuation F Γ₀) {θ g : F}
    (hθ : θ ^ p - θ = g) (hfar : ∀ b : K, 1 < w (θ - algebraMap K F b))
    (hroot : ∀ a : K, ∃ α : F, α ^ p - α = algebraMap K F a)
    (hsep : ∀ α : F, IsAlgebraic K α → ∃ b : K, w (θ - algebraMap K F b) < w (θ - α)) (a : K) :
    1 < w (g - algebraMap K F a) := by
  obtain ⟨b, hb⟩ := exists_valuation_pow_lt_of_artinSchreier w hθ hfar hroot hsep a
  exact lt_trans (one_lt_pow₀ (hfar b) (Fact.out : p.Prime).ne_zero) hb

/-- **The distance of `g` is not attained.** Under the hypotheses of `Singularity.exists_valuation_pow_lt_of_artinSchreier`, for each `a ∈ K` some `a' ∈ K` has `w(g - a') < w(g - a)`, and `a'` can be taken of the form `℘(b)`. -/
theorem exists_valuation_sub_artinSchreier_lt (w : Valuation F Γ₀) {θ g : F}
    (hθ : θ ^ p - θ = g) (hfar : ∀ b : K, 1 < w (θ - algebraMap K F b))
    (hroot : ∀ a : K, ∃ α : F, α ^ p - α = algebraMap K F a)
    (hsep : ∀ α : F, IsAlgebraic K α → ∃ b : K, w (θ - algebraMap K F b) < w (θ - α)) (a : K) :
    ∃ b : K, w (g - algebraMap K F (b ^ p - b)) < w (g - algebraMap K F a) := by
  obtain ⟨b, hb⟩ := exists_valuation_pow_lt_of_artinSchreier w hθ hfar hroot hsep a
  exact ⟨b, by rwa [valuation_sub_artinSchreier_eq_pow w hθ (hfar b)]⟩

/-- **Each approximation from the base is far.** Let `K → N → F` be a tower, let `θ ^ p - θ = g` with `g ∈ N`, let each `u ∈ N` with `w(u) ≤ 1` be `r ^ p - r` for some `r ∈ N`, and let `θ ∉ N`. Then `w(θ - b) > 1` for each `b ∈ K`. In the notes `N` is henselian with an algebraically closed residue field (Volume 9, Lemma 4.2.19 of the handbook). -/
theorem one_lt_valuation_sub_of_artinSchreierClosed {N : Type*} [Field N] [Algebra K N]
    [Algebra N F] [IsScalarTower K N F] (w : Valuation F Γ₀) {θ : F} {g : N}
    (hθ : θ ^ p - θ = algebraMap N F g)
    (hAS : ∀ u : N, w (algebraMap N F u) ≤ 1 → ∃ r : N, r ^ p - r = u)
    (hθN : ∀ c : N, θ ≠ algebraMap N F c) (b : K) : 1 < w (θ - algebraMap K F b) := by
  rw [IsScalarTower.algebraMap_apply K N F]
  exact one_lt_valuation_sub_algebraMap (w.comap (algebraMap N F)) w (fun _ => rfl) hθ hAS hθN _

/-- **Lemma B of the notes (K4 over a defectless base).** Let `K → N → F` be a tower, and let `θ ^ p - θ = g` with `g ∈ N` and `θ ∉ N`. Assume that each `u ∈ N` with `w(u) ≤ 1` is in `℘(N)`, that the distance of `θ` from `K` is not attained, that each element of `F` algebraic over `K` has a best approximation in `K`, and that `F` contains a root of `X ^ p - X - a` for each `a ∈ K`. Then for each `s`, some `a ∈ K` has `w(g - a) < s` if and only if some `b ∈ K` has `w(θ - b) ^ p < s`. In additive notation, `dist(θ, K) = (1/p) dist(g, K) ≤ 0`. -/
theorem exists_valuation_sub_lt_iff_artinSchreier_of_bestApprox {N : Type*} [Field N]
    [Algebra K N] [Algebra N F] [IsScalarTower K N F] (w : Valuation F Γ₀) {θ : F} {g : N}
    (hθ : θ ^ p - θ = algebraMap N F g)
    (hAS : ∀ u : N, w (algebraMap N F u) ≤ 1 → ∃ r : N, r ^ p - r = u)
    (hθN : ∀ c : N, θ ≠ algebraMap N F c)
    (hnot : ∀ b : K, ∃ b' : K, w (θ - algebraMap K F b') < w (θ - algebraMap K F b))
    (hbest : ∀ α : F, IsAlgebraic K α →
      ∃ b₀ : K, ∀ b : K, w (α - algebraMap K F b₀) ≤ w (α - algebraMap K F b))
    (hroot : ∀ a : K, ∃ α : F, α ^ p - α = algebraMap K F a) (s : Γ₀) :
    (∃ a : K, w (algebraMap N F g - algebraMap K F a) < s) ↔
      ∃ b : K, w (θ - algebraMap K F b) ^ p < s :=
  exists_valuation_sub_lt_iff_artinSchreier w hθ
    (one_lt_valuation_sub_of_artinSchreierClosed w hθ hAS hθN) hroot
    (fun _ hα => exists_valuation_sub_lt_of_isAlgebraic_of_bestApprox w hnot hbest hα) s

/-- **K4 for a limit of transcendental type.** Let `θ` be a limit of a pseudo Cauchy sequence `c` in `K` of transcendental type, let `θ ^ p - θ = g`, let `w(θ - b) > 1` for each `b ∈ K`, and let `F` contain a root of `X ^ p - X - a` for each `a ∈ K`. Then for each `s`, some `a ∈ K` has `w(g - a) < s` if and only if some `b ∈ K` has `w(θ - b) ^ p < s`. -/
theorem IsTranscendentalPseudoLimit.exists_valuation_sub_lt_iff_artinSchreier
    {W : ValuationSubring F} {c : ℕ → K} {θ g : F} (h : IsTranscendentalPseudoLimit W c θ)
    (hθ : θ ^ p - θ = g) (hfar : ∀ b : K, 1 < W.valuation (θ - algebraMap K F b))
    (hroot : ∀ a : K, ∃ α : F, α ^ p - α = algebraMap K F a) (s : W.ValueGroup) :
    (∃ a : K, W.valuation (g - algebraMap K F a) < s) ↔
      ∃ b : K, W.valuation (θ - algebraMap K F b) ^ p < s :=
  _root_.Singularity.exists_valuation_sub_lt_iff_artinSchreier W.valuation hθ hfar hroot
    (fun _ hα => h.exists_valuation_sub_lt_valuation_sub_of_isAlgebraic hα) s

end ArtinSchreier

end Singularity
