/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.RingTheory.GradedAlgebra.Radical
import Singularity.AllFields.WeierstrassProj
import Singularity.Scheme.ProjectiveClosure

/-!
# The projective Weierstrass scheme is integral

For Proposition 23.3.5 of Volume 10 of the handbook (map node SG0V10230H). For a Weierstrass
equation `E` over a field `F`, the homogeneous Weierstrass cubic `G` generates a prime ideal of
`F[X, Y, Z]`, so `W(E) = Proj F[X, Y, Z] ⧸ (G)` is an integral scheme. The proof of the
proposition uses this to speak of the function field of `W(E)`.

The proof: the dehomogenization `X ↦ X`, `Y ↦ Y`, `Z ↦ 1` sends `G` to the affine Weierstrass
polynomial `g`, which is prime in `F[X][Y]` (Mathlib). By the criterion for homogeneous ideals it
is enough to show that a homogeneous `p` whose dehomogenization is divisible by `g` lies in `(G)`.
Write the dehomogenization of `p` as `g h`, and let `H` be a homogenization of `h`. Then
`Z ^ e p - G H` is homogeneous with dehomogenization `0`, so it is `0`. Since `Z` is prime and
does not divide `G`, this gives `p ∈ (G)`.

## Main results

* `isPrime_weierstrassIdeal`: the ideal `(G)` of `F[X, Y, Z]` is prime.
* `isIntegral_weierstrassProj`: `W(E)` is integral.
-/

universe u

namespace Singularity

open AlgebraicGeometry MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

variable {F : Type u} [Field F]

/-- The dehomogenization `F[X, Y, Z] → F[X][Y]` with `X ↦ X`, `Y ↦ Y` and `Z ↦ 1`. -/
noncomputable def weierstrassDehomogenize :
    MvPolynomial (Fin 3) F →ₐ[F] Polynomial (Polynomial F) :=
  aeval ![Polynomial.C Polynomial.X, Polynomial.X, 1]

/-- The map `F[X][Y] → F[X, Y, Z]` with `X ↦ X` and `Y ↦ Y`. -/
noncomputable def weierstrassLift : Polynomial (Polynomial F) →+* MvPolynomial (Fin 3) F :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom C (X 0)) (X 1)

theorem weierstrassDehomogenize_lift (p : Polynomial (Polynomial F)) :
    weierstrassDehomogenize (weierstrassLift p) = p := by
  have hC : ((weierstrassDehomogenize (F := F)).toRingHom.comp weierstrassLift).comp
      Polynomial.C = Polynomial.C :=
    Polynomial.ringHom_ext (fun c ↦ by simp [weierstrassLift, weierstrassDehomogenize])
      (by simp [weierstrassLift, weierstrassDehomogenize])
  have h : (weierstrassDehomogenize (F := F)).toRingHom.comp weierstrassLift = RingHom.id _ :=
    Polynomial.ringHom_ext (fun a ↦ congr($hC a))
      (by simp [weierstrassLift, weierstrassDehomogenize])
  exact congr($h p)

theorem weierstrassDehomogenize_X_zero :
    weierstrassDehomogenize (X 0 : MvPolynomial (Fin 3) F) = Polynomial.C Polynomial.X :=
  aeval_X _ _

theorem weierstrassDehomogenize_X_one :
    weierstrassDehomogenize (X 1 : MvPolynomial (Fin 3) F) = Polynomial.X :=
  aeval_X _ _

theorem weierstrassDehomogenize_X_two :
    weierstrassDehomogenize (X 2 : MvPolynomial (Fin 3) F) = 1 :=
  aeval_X _ _

variable (E : WeierstrassCurve F)

/-- The dehomogenization of the homogeneous Weierstrass cubic `G` is the affine Weierstrass
polynomial. -/
theorem weierstrassDehomogenize_polynomial :
    weierstrassDehomogenize E.toProjective.polynomial = E.toAffine.polynomial := by
  simp only [WeierstrassCurve.Projective.polynomial, WeierstrassCurve.Affine.polynomial, map_sub,
    map_add, map_mul, map_pow, weierstrassDehomogenize_X_zero, weierstrassDehomogenize_X_one,
    weierstrassDehomogenize_X_two, weierstrassDehomogenize, aeval_C, Polynomial.algebraMap_apply,
    Polynomial.algebraMap_eq, Polynomial.C_add, Polynomial.C_mul, Polynomial.C_pow]
  ring

/-- A homogeneous polynomial whose dehomogenization is `0` is `0`. -/
theorem eq_zero_of_isHomogeneous_of_weierstrassDehomogenize {r : MvPolynomial (Fin 3) F} {n : ℕ}
    (hr : r.IsHomogeneous n) (h : weierstrassDehomogenize r = 0) : r = 0 := by
  let K := FractionRing (MvPolynomial (Fin 3) F)
  let ι := algebraMap (MvPolynomial (Fin 3) F) K
  have hz : ι (X 2) ≠ 0 :=
    (map_ne_zero_iff ι (IsFractionRing.injective _ K)).mpr (X_ne_zero 2)
  let P : Fin 3 → K := ![ι (X 0) / ι (X 2), ι (X 1) / ι (X 2), 1]
  let g : Polynomial (Polynomial F) →+* K :=
    Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (ι.comp C) (P 0)) (P 1)
  have hg : g.comp (weierstrassDehomogenize (F := F)).toRingHom = eval₂Hom (ι.comp C) P := by
    refine MvPolynomial.ringHom_ext (fun c ↦ ?_) fun i ↦ ?_
    · simp [g, weierstrassDehomogenize, Polynomial.algebraMap_apply]
    · fin_cases i <;> simp [g, weierstrassDehomogenize, P]
  have hP : (fun j ↦ ι (X 2) * P j) = ι ∘ X := by
    funext j
    fin_cases j <;> simp [P, mul_div_cancel₀ _ hz]
  have h0 : ι r = 0 := by
    rw [← eval₂_eta r, eval₂_comp_left, ← hP, eval₂_mul_of_isHomogeneous hr, ← coe_eval₂Hom,
      ← hg, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, h, map_zero, mul_zero]
  exact (map_eq_zero_iff ι (IsFractionRing.injective _ K)).mp h0

/-- `Z` does not divide the homogeneous Weierstrass cubic `G`: `G(1, 0, 0) = -1`. -/
theorem not_X_two_dvd_polynomial : ¬ X 2 ∣ E.toProjective.polynomial := by
  rintro ⟨s, hs⟩
  have h := congrArg (eval ![1, 0, 0]) hs
  simp [WeierstrassCurve.Projective.polynomial] at h

/-- If `Z ^ e p ∈ (G)` then `p ∈ (G)`. -/
theorem mem_span_of_X_two_pow_mul_mem {p : MvPolynomial (Fin 3) F} (e : ℕ)
    (h : X 2 ^ e * p ∈ Ideal.span {E.toProjective.polynomial}) :
    p ∈ Ideal.span {E.toProjective.polynomial} := by
  induction e generalizing p with
  | zero => simpa using h
  | succ e ih =>
    have h' := ih (p := X 2 * p) (by rwa [← mul_assoc, ← pow_succ])
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp h'
    obtain ⟨t', rfl⟩ := ((X_prime (σ := Fin 3) (R := F) (i := 2)).dvd_or_dvd
      ⟨p, ht⟩).resolve_right (not_X_two_dvd_polynomial E)
    refine Ideal.mem_span_singleton'.mpr ⟨t', mul_left_cancel₀ (X_ne_zero (2 : Fin 3)) ?_⟩
    rw [← ht]
    ring

/-- A homogeneous polynomial whose dehomogenization is divisible by the affine Weierstrass
polynomial lies in `(G)`. -/
theorem mem_span_of_isHomogeneous {p : MvPolynomial (Fin 3) F} {d : ℕ} (hp : p.IsHomogeneous d)
    (h : E.toAffine.polynomial ∣ weierstrassDehomogenize p) :
    p ∈ Ideal.span {E.toProjective.polynomial} := by
  obtain ⟨h, hh⟩ := h
  set q := weierstrassLift h
  set N := q.totalDegree + d
  let H := ∑ k ∈ Finset.range (N + 1), X 2 ^ (N - k) * homogeneousComponent k q
  have hH : H.IsHomogeneous N := by
    refine IsHomogeneous.sum _ _ _ fun k hk ↦ ?_
    have hk : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simpa [Nat.sub_add_cancel hk] using
      (isHomogeneous_X_pow (R := F) 2 (N - k)).mul (homogeneousComponent_isHomogeneous k q)
  have hq : ∑ k ∈ Finset.range (N + 1), homogeneousComponent k q = q := by
    rw [← Finset.sum_subset (Finset.range_subset_range.mpr (by omega : q.totalDegree + 1 ≤ N + 1))
      fun k _ hk ↦ homogeneousComponent_eq_zero k q (by simp at hk; omega)]
    exact sum_homogeneousComponent q
  have hρH : weierstrassDehomogenize H = h := by
    simp only [H, map_sum, map_mul, map_pow, weierstrassDehomogenize_X_two, one_pow, one_mul]
    rw [← map_sum, hq, weierstrassDehomogenize_lift]
  have hG := isHomogeneous_weierstrassPolynomial E
  have hr : (X 2 ^ (N + 3 - d) * p - E.toProjective.polynomial * H).IsHomogeneous (N + 3) := by
    have h1 : (X 2 ^ (N + 3 - d) * p).IsHomogeneous (N + 3) := by
      have h := (isHomogeneous_X_pow (R := F) (2 : Fin 3) (N + 3 - d)).mul hp
      rwa [Nat.sub_add_cancel (by omega : d ≤ N + 3)] at h
    have h2 : (E.toProjective.polynomial * H).IsHomogeneous (N + 3) := by
      have h := hG.mul hH
      rwa [add_comm] at h
    exact (mem_homogeneousSubmodule _ _).mp (Submodule.sub_mem _
      ((mem_homogeneousSubmodule _ _).mpr h1) ((mem_homogeneousSubmodule _ _).mpr h2))
  have h0 := eq_zero_of_isHomogeneous_of_weierstrassDehomogenize hr (by
    rw [map_sub, map_mul, map_mul, map_pow, weierstrassDehomogenize_X_two, one_pow, one_mul, hρH,
      weierstrassDehomogenize_polynomial, hh, sub_self])
  refine mem_span_of_X_two_pow_mul_mem E (N + 3 - d) (Ideal.mem_span_singleton'.mpr ⟨H, ?_⟩)
  rw [mul_comm H]
  exact (sub_eq_zero.mp h0).symm

/-- If `p ∈ (G)` then the affine Weierstrass polynomial divides the dehomogenization of `p`. -/
theorem dvd_weierstrassDehomogenize_of_mem_span {p : MvPolynomial (Fin 3) F}
    (h : p ∈ Ideal.span {E.toProjective.polynomial}) :
    E.toAffine.polynomial ∣ weierstrassDehomogenize p := by
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp h
  rw [map_mul, weierstrassDehomogenize_polynomial]
  exact dvd_mul_left _ _

/-- **The ideal `(G)` of `F[X, Y, Z]` is prime.** -/
theorem isPrime_weierstrassIdeal : (weierstrassIdeal E).toIdeal.IsPrime := by
  have hprime : Prime E.toAffine.polynomial := E.toAffine.irreducible_polynomial.prime
  refine Ideal.IsHomogeneous.isPrime_of_homogeneous_mem_or_mem (𝒜 := homogeneousSubmodule (Fin 3) F)
    (weierstrassIdeal E).isHomogeneous ?_ fun {x y} ⟨i, hx⟩ ⟨j, hy⟩ hxy ↦ ?_
  · intro htop
    have h1 := dvd_weierstrassDehomogenize_of_mem_span E (p := 1) (by
      change (1 : MvPolynomial (Fin 3) F) ∈ (weierstrassIdeal E).toIdeal
      rw [htop]
      exact Submodule.mem_top)
    rw [map_one] at h1
    exact hprime.not_isUnit (isUnit_of_dvd_one h1)
  · have h := dvd_weierstrassDehomogenize_of_mem_span E hxy
    rw [map_mul] at h
    rcases hprime.dvd_or_dvd h with h | h
    · exact Or.inl (mem_span_of_isHomogeneous E ((mem_homogeneousSubmodule _ _).mp hx) h)
    · exact Or.inr (mem_span_of_isHomogeneous E ((mem_homogeneousSubmodule _ _).mp hy) h)

instance : IsDomain (MvPolynomial (Fin 3) F ⧸ (weierstrassIdeal E).toIdeal) :=
  have := isPrime_weierstrassIdeal E
  Ideal.Quotient.isDomain _

/-- **`W(E)` is an integral scheme.** -/
theorem isIntegral_weierstrassProj : IsIntegral (weierstrassProj E) := by
  have hZ : (X 2 : MvPolynomial (Fin 3) F) ∈ homogeneousSubmodule (Fin 3) F 1 :=
    (mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X F 2)
  refine isIntegral_proj _ (quotientGrading.mk_mem _ hZ) one_pos fun h0 ↦ ?_
  have h := dvd_weierstrassDehomogenize_of_mem_span E (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  rw [weierstrassDehomogenize_X_two] at h
  exact E.toAffine.irreducible_polynomial.not_isUnit (isUnit_of_dvd_one h)

end Singularity
