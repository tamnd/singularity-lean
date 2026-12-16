/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.ChainConditionsRound
import Singularity.Frames.FlowDivisibility

/-!
# The ball of amount one keeps the boundary

This file is part of item PC.9, step 3, of the route for Statement P on issue #1432. Let `x` be a `p`-basis of the function field of a frame `A`, and let `z` be a point at which `x` lifts to germs `y` that form a local `p`-basis (every germ is a sum `∑_c g_c^p y^c`). One ball direction of amount `1` is the log translation `x_j ↦ x_j (1 + X)` when `x_j` is a log coordinate, and the translation `x_j ↦ x_j + X` otherwise. If a monomial `y^n` in the log coordinates lies in the radical of `(a)`, then the ball direction maps `a` to a series with coefficients in `a 𝒪_{X,z}` (`Singularity.LinkFrame.coeffsIn_span_ballFlow_of_mem_radical`).

The hypothesis on the log coordinates cannot be dropped. For the boundary `(x)` and the translation `x ↦ x + X`, the coefficient of `X` is `1`, which does not lie in `(x)`.

## The proof

* A member of a `p`-basis of a nontrivial ring is not zero (`Singularity.IsRingPBasis.ne_zero`): otherwise the monomial `x_i` gives two expansions of `0`.
* The ball direction maps every germ to a series of germs (`Singularity.coeff_mem_range_of_frobenius`), since it maps each `y_i` to `y_i`, `y_i + X` or `y_i (1 + X)`.
* It maps `y^n` to `y^n (1 + X)^(n_j)` or to `y^n`, because `n_j ≠ 0` only for log coordinates. So `Θ(y^n)` has coefficients in `y^n 𝒪_{X,z}`.
* Since `y^n ∈ √(a)` and `𝒪_{X,z}` is a Noetherian normal local domain, `Θ(a)` has coefficients in `a 𝒪_{X,z}` (`Singularity.coeffsIn_span_of_mem_radical`).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry PowerSeries

universe u

namespace Singularity

section PBasis

variable {R ι : Type*} [CommRing R] [Nontrivial R] [Fintype ι] [DecidableEq ι] {p : ℕ}
  [Fact p.Prime] [CharP R p] {x : ι → R}

/-- A member of a `p`-basis of a nontrivial ring is not zero. If `x_i = 0`, the monomial `x_i` with coefficient `1` and the zero sum are two expansions of `0` with different coefficients. -/
theorem IsRingPBasis.ne_zero (hx : IsRingPBasis p x) (i : ι) : x i ≠ 0 := by
  intro h0
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  let c : ι → Fin p := fun l => if l = i then ⟨1, hp⟩ else ⟨0, by omega⟩
  have hc : taylorMonomial x (fun l => ((c l : Fin p) : ℕ)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (by simp [c, h0])
  have h := hx.unique (fun d => if d = c then 1 else 0) 0 (by
    rw [Finset.sum_eq_single c (fun d _ hd => by simp [hd, zero_pow (by omega : p ≠ 0)])
      (fun h => absurd (Finset.mem_univ c) h)]
    simp [hc, zero_pow (by omega : p ≠ 0)]) c
  simp [zero_pow (by omega : p ≠ 0)] at h

end PBasis

namespace LinkFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} {p : ℕ} [Fact p.Prime]
  [CharP A.X.functionField p] {r : ℕ} {xA : Fin r → A.X.functionField}

/-- One ball direction of amount `1` maps a member `y_i` of the lifted `p`-basis to a series of germs. -/
private theorem ballFlow_coord_mem_range (hxA : IsRingPBasis p xA) (b : Bool) (j : Fin r) {z : A.X}
    {y : Fin r → A.X.presheaf.stalk z} (hy : ∀ i, algebraMap _ _ (y i) = xA i) (i : Fin r) :
    (if b then logFlow hxA 1 j else translationFlow hxA 1 j) (algebraMap _ _ (y i)) ∈
      (PowerSeries.map (algebraMap (A.X.presheaf.stalk z) A.X.functionField)).range := by
  rw [hy]
  by_cases hij : i = j
  · subst hij
    cases b
    · refine ⟨PowerSeries.C (y i) + PowerSeries.X, ?_⟩
      simp [translationFlow_coord_self, hy]
    · refine ⟨PowerSeries.C (y i) * (1 + PowerSeries.X), ?_⟩
      simp [logFlow_coord_self, hy]
  · cases b
    · exact ⟨PowerSeries.C (y i), by simp [translationFlow_coord_of_ne hxA _ hij, hy]⟩
    · exact ⟨PowerSeries.C (y i), by simp [logFlow_coord_of_ne hxA _ hij, hy]⟩

/-- One ball direction of amount `1` maps `y^n` to `y^n (1 + X)^(n_j)` when `n_j ≠ 0` only for log coordinates. -/
private theorem ballFlow_taylorMonomial (hxA : IsRingPBasis p xA) (isLog : Fin r → Bool)
    {z : A.X} {y : Fin r → A.X.presheaf.stalk z} (hy : ∀ i, algebraMap _ _ (y i) = xA i)
    (n : Fin r → ℕ) (hn : ∀ j, n j ≠ 0 → isLog j = true) (j : Fin r) :
    (if isLog j then logFlow hxA 1 j else translationFlow hxA 1 j)
        (algebraMap _ _ (taylorMonomial y n)) =
      PowerSeries.C (algebraMap _ A.X.functionField (taylorMonomial y n)) *
        (1 + PowerSeries.X) ^ n j := by
  have hfac : ∀ l, (if isLog j then logFlow hxA 1 j else translationFlow hxA 1 j) (xA l) ^ n l =
      PowerSeries.C (xA l ^ n l) * (if l = j then (1 + PowerSeries.X) ^ n j else 1) := by
    intro l
    by_cases hlj : l = j
    · subst hlj
      by_cases hl : n l = 0
      · simp [hl]
      · simp only [hn l hl, ↓reduceIte, logFlow_coord_self, map_one, one_mul, mul_pow, map_pow]
    · simp only [hlj, ↓reduceIte, mul_one, map_pow]
      split_ifs
      · rw [logFlow_coord_of_ne hxA _ hlj]
      · rw [translationFlow_coord_of_ne hxA _ hlj]
  simp only [taylorMonomial, map_prod, map_pow, hy, hfac, Finset.prod_mul_distrib,
    Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- **The ball of amount one keeps the boundary** (item PC.9). Let `x` be a `p`-basis of the function field, lifted at `z` to germs `y` that form a local `p`-basis, and let `isLog` mark the log coordinates. If a monomial `y^n` in the log coordinates lies in the radical of `(a)`, then the ball direction `j` of amount `1` (the log translation `x_j ↦ x_j (1 + X)` for a log coordinate, the translation `x_j ↦ x_j + X` otherwise) maps `a` to a series with coefficients in `a 𝒪_{X,z}`. -/
theorem coeffsIn_span_ballFlow_of_mem_radical (hxA : IsRingPBasis p xA) (isLog : Fin r → Bool)
    {z : A.X} {y : Fin r → A.X.presheaf.stalk z} (hy : ∀ j, algebraMap _ _ (y j) = xA j)
    (hfrob : ∀ f, ∃ g : (Fin r → Fin p) → A.X.presheaf.stalk z,
      f = ∑ c, g c ^ p * taylorMonomial y fun l => (c l : ℕ))
    {a : A.X.presheaf.stalk z} (n : Fin r → ℕ) (hn : ∀ j, n j ≠ 0 → isLog j = true)
    (hcover : taylorMonomial y n ∈ (Ideal.span {a}).radical) (j : Fin r) :
    CoeffsIn (Ideal.span {a})
      ((if isLog j then logFlow hxA 1 j else translationFlow hxA 1 j) (algebraMap _ _ a)) := by
  have : LocallyOfFiniteType A.toBase := IsVariety.finiteType
  have : IsLocallyNoetherian A.X := LocallyOfFiniteType.isLocallyNoetherian A.toBase
  have := A.isIntegrallyClosed z
  have hΘ0 : ∀ q, constantCoeff
      ((if isLog j then logFlow hxA 1 j else translationFlow hxA 1 j) q) = q := fun q => by
    split_ifs
    · exact constantCoeff_logFlow hxA 1 j q
    · exact constantCoeff_translationFlow hxA 1 j q
  have hΘ : ∀ s : A.X.presheaf.stalk z, CoeffsIn (⊤ : Ideal _)
      ((if isLog j then logFlow hxA 1 j else translationFlow hxA 1 j) (algebraMap _ _ s)) :=
    fun s m => by
      obtain ⟨t, ht⟩ := coeff_mem_range_of_frobenius (algebraMap _ _) y hfrob hΘ0
        (ballFlow_coord_mem_range hxA (isLog j) j hy) s m
      exact ⟨t, Submodule.mem_top, ht⟩
  have hy0 : ∀ l, y l ≠ 0 := fun l h0 => hxA.ne_zero l (by rw [← hy l, h0, map_zero])
  have hg0 : taylorMonomial y n ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun l _ => pow_ne_zero _ (hy0 l)
  refine coeffsIn_span_of_mem_radical _ hΘ0 hΘ hg0 (fun m => ?_) hcover
  rw [ballFlow_taylorMonomial hxA isLog hy n hn j, PowerSeries.coeff_C_mul]
  refine ⟨taylorMonomial y n * ((1 + PowerSeries.X) ^ n j : PowerSeries _).coeff m,
    Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _), ?_⟩
  rw [map_mul, ← PowerSeries.coeff_map]
  simp

end LinkFrame

end Singularity
