/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.CotangentHeight
import Singularity.Control.PrimeBranches
import Singularity.Frames.DirectionData
import Singularity.Frames.Hartogs.Translate
import Singularity.Frames.PushBallCentreRing
import Singularity.Scheme.SncLogRegular

/-!
# Boundary sections of a regular ring chart

Statement P (issue #1432), item PC.7f, step (G19 frame). Let `z` be a ring chart of `K` whose ring is regular local with coordinates `ξ`, and `p ≠ 0` in `z` with `√(p z) = (ξ^1) z`, where `ξ^1` is the product of the monomial coordinates. A flow `τ : K → K⟦σ⟧` that keeps `z` and maps `p` to a unit multiple then maps every boundary section of `p` in `z` to a unit multiple.

* A prime factor of a unit multiple is a unit multiple: if `p = x^n c` with `x ∤ c`, then `τ(x)^n τ(c) = 0` in the domain `(A/x)⟦σ⟧` and `τ(c)` has constant term `c ≠ 0` there.
* The coordinates of `z` are primes and `p` divides a power of `ξ^1`, so a boundary section, which divides a power of `p`, is a unit times a product of monomial coordinates.

## Main results

* `mapsToUnitMultiple_of_prime_dvd`: a prime factor of a unit multiple is a unit multiple.
* `mapsToUnitMultiple_of_isBoundarySection`: `τ` maps boundary sections of `p` in `z` to unit multiples.

For example, over `k = 𝔽₂` with `z = k[x, y]_(x, y)`, `ξ = (x, y)`, `p = x^2 y` and `x, y` both monomial, the boundary sections are the `u x^a y^b` with `u` a unit, and a flow with `τ(x) = x` and `τ(y) = y (1 + x X)` maps each of them to a unit multiple.
-/

open MvPowerSeries

universe u

namespace Singularity.Hartogs

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable {σ : Type*}

/-- **A prime factor of a unit multiple is a unit multiple.** If `τ` keeps `A`, maps `p ≠ 0` to
a unit multiple over `A`, and `x` is a prime of `A` dividing `p`, then `τ` maps `x` to a unit
multiple. Write `p = x^n c` with `x ∤ c`; in `(A/x)⟦σ⟧`, a domain, `τ(x)^n τ(c) = 0` and the
constant term of `τ(c)` is `c ≠ 0`, so `τ(x) ≡ 0` modulo `x`. -/
theorem mapsToUnitMultiple_of_prime_dvd {τ : K →ₐ[k] MvPowerSeries σ K} {A : Subring K}
    [WfDvdMonoid A] (hτ : PreservesSubring τ A) (hτ0 : ∀ f, constantCoeff (τ f) = f) {p x : A}
    (hp0 : p ≠ 0) (hx : Prime x) (hxp : x ∣ p) (hτp : MapsToUnitMultiple τ A p) :
    MapsToUnitMultiple τ A x := by
  classical
  obtain ⟨n, c, hxc, rfl⟩ := WfDvdMonoid.max_power_factor hp0 hx.irreducible
  have hn : n ≠ 0 := by
    rintro rfl
    rw [pow_zero, one_mul] at hxp
    exact hxc hxp
  have : (Ideal.span {x}).IsPrime := (Ideal.span_singleton_prime hx.ne_zero).2 hx
  set Θ := restrictFlow τ hτ
  let ψ : A →+* MvPowerSeries σ (A ⧸ Ideal.span {x}) := (map (Ideal.Quotient.mk _)).comp Θ
  have hψ : ∀ f d, coeff d (ψ f) = 0 ↔ x ∣ coeff d (Θ f) := fun f d => by
    rw [RingHom.comp_apply, coeff_map, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  have hcoe : ∀ (f : A) d, ((coeff d (Θ f) : A) : K) = coeff d (τ f) := fun f d => by
    rw [← map_restrictFlow τ hτ f, coeff_map]; rfl
  obtain ⟨U, hU, -, hτU⟩ := hτp
  have h0 : ψ (x ^ n * c) = 0 := by
    ext d
    rw [map_zero, hψ]
    refine (dvd_mul_of_dvd_left (dvd_pow_self x hn) c).trans ⟨⟨coeff d U, hU d⟩, Subtype.ext ?_⟩
    rw [hcoe, hτU, coeff_C_mul]; rfl
  have hc : ψ c ≠ 0 := fun h => hxc (by
    have h := (hψ c 0).1 (by rw [h, map_zero])
    rwa [show coeff 0 (Θ c) = c from Subtype.ext (by
      rw [hcoe, coeff_zero_eq_constantCoeff_apply, hτ0])] at h)
  rw [map_mul, map_pow, mul_eq_zero, or_iff_left hc, pow_eq_zero_iff hn] at h0
  choose a ha using fun d => (hψ x d).1 (by rw [h0, map_zero])
  have hkey : ∀ d, coeff d (τ x) = x * a d := fun d => by rw [← hcoe, ha, MulMemClass.coe_mul]
  let U : MvPowerSeries σ K := fun d => (a d : K)
  refine ⟨U, fun d => (a d).2, ?_, ?_⟩
  · have h := hkey 0
    rw [coeff_zero_eq_constantCoeff_apply, hτ0] at h
    rw [← coeff_zero_eq_constantCoeff_apply]
    exact (mul_eq_left₀ fun h0 => hx.ne_zero (Subtype.ext h0)).1 h.symm
  · ext d
    rw [coeff_C_mul]
    exact hkey d

section Factor

open IsLocalRing

/-- The coordinate `ξ_i` of a ring chart, in its ring. -/
private def ringCoord (z : RingChart K) (i : Fin z.d) : z.ring.toSubring :=
  ⟨z.coord i, z.coord_mem i⟩

variable (z : RingChart K) [IsNoetherianRing z.ring.toSubring]
  (hzm : Ideal.span (Set.range fun i => (⟨z.coord i, z.coord_mem i⟩ : z.ring.toSubring)) =
    maximalIdeal z.ring.toSubring) (hzd : ringKrullDim z.ring.toSubring = z.d) {p : K}
  (hzrad : ∀ f ∈ z.ring.toSubring, (∃ n : ℕ, ∃ g ∈ z.ring.toSubring, f ^ n = g * p) ↔
    ∃ g ∈ z.ring.toSubring, f = g * z.mono 1)

include hzm hzd in
/-- The coordinates of a regular ring chart are primes. -/
private theorem prime_ringCoord (i : Fin z.d) : Prime (ringCoord z i) := by
  have hcard : ringKrullDim z.ring.toSubring = Fintype.card (Fin z.d) := by
    rw [hzd, Fintype.card_fin]
  have := isRegularLocalRing_of_span_eq_maximalIdeal hzm hcard
  have hs := Algebra.isPrime_and_height_span_image (ringCoord z) hzm hcard {i}
  rw [Set.image_singleton, Nat.card_unique, Nat.cast_one] at hs
  refine (Ideal.span_singleton_prime fun h0 => ?_).1 hs.1
  rw [h0, Ideal.span_singleton_eq_bot.2 rfl, (Ideal.height_eq_zero_iff_eq_bot).2 rfl] at hs
  exact zero_ne_one hs.2

omit [IsNoetherianRing z.ring.toSubring] in
include hzrad in
/-- `p` divides a power of the product of the monomial coordinates in `z`, by the radical clause. -/
private theorem exists_dvd_prod_pow (hp : p ∈ z.ring.toSubring) :
    ∃ n, (⟨p, hp⟩ : z.ring.toSubring) ∣ ∏ i : {i // z.monomial i = true}, ringCoord z i ^ n := by
  obtain ⟨n, g, hg, hgp⟩ := (hzrad (z.mono 1) (by
    unfold RingChart.mono
    exact Subring.prod_mem _ fun i _ => by
      split_ifs
      exacts [pow_mem (z.coord_mem i) _, one_mem _])).2 ⟨1, one_mem _, (one_mul _).symm⟩
  refine ⟨n, ⟨g, hg⟩, Subtype.ext ?_⟩
  simp only [SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow, MulMemClass.coe_mul, ringCoord]
  rw [Finset.prod_pow, mul_comm p g, ← hgp]
  unfold RingChart.mono
  rw [← Finset.prod_filter]
  simp only [Pi.one_apply, pow_one]
  rw [Finset.prod_subtype (Finset.univ.filter fun i => z.monomial i = true)
    (p := fun i => z.monomial i = true) (fun i => by simp) z.coord]

include hzm hzd hzrad

/-- **The flow maps boundary sections of a regular chart to unit multiples.** If the ring of `z`
is regular with coordinates `ξ`, `√(p z) = (ξ^1) z`, and `τ` keeps `z` and maps `p ≠ 0` to a
unit multiple, then `τ` maps every boundary section of `p` in `z` to a unit multiple: such a
section divides a power of `ξ^1`, so it is a unit times a product of monomial coordinates dividing
`p`, which are prime factors of `p`, and units of `z` are unit multiples. -/
theorem mapsToUnitMultiple_of_isBoundarySection (hp0 : p ≠ 0) (hp : p ∈ z.ring.toSubring)
    {τ : K →ₐ[k] MvPowerSeries σ K} (hτ : PreservesSubring τ z.ring.toSubring)
    (hτ0 : ∀ f, constantCoeff (τ f) = f) (hτp : MapsToUnitMultiple τ z.ring.toSubring p) {b : K}
    (hb : IsBoundarySection z.ring.toSubring p b) : MapsToUnitMultiple τ z.ring.toSubring b := by
  obtain ⟨n, hn⟩ := exists_dvd_prod_pow z hzrad hp
  obtain ⟨hbz, m, c, hc, hpm⟩ := hb
  have hbp : (⟨b, hbz⟩ : z.ring.toSubring) ∣ ⟨p, hp⟩ ^ m :=
    ⟨⟨c, hc⟩, Subtype.ext (by rw [SubmonoidClass.coe_pow, MulMemClass.coe_mul]; exact hpm)⟩
  obtain ⟨e, hab⟩ := exists_associated_prod_pow_of_dvd
    (fun i : {i // z.monomial i = true} => prime_ringCoord z hzm hzd i.1) (fun _ => n * m)
    (hbp.trans ((pow_dvd_pow_of_dvd hn m).trans (Eq.dvd (by
      rw [← Finset.prod_pow]; simp only [← pow_mul]))))
  have hdvd := hab.symm.dvd.trans hbp
  obtain ⟨u, hu⟩ := hab
  rw [show b = (((∏ i, ringCoord z i.1 ^ e i) * ↑u⁻¹ : z.ring.toSubring) : K) from
    congrArg Subtype.val ((Units.eq_mul_inv_iff_mul_eq u).2 hu), MulMemClass.coe_mul,
    SubmonoidClass.coe_finsetProd]
  refine Submonoid.mul_mem (unitMultiples τ z.ring.toSubring)
    (Submonoid.prod_mem _ fun i _ => ?_) ?_
  · rw [SubmonoidClass.coe_pow]
    rcases Nat.eq_zero_or_pos (e i) with h | h
    · rw [h, pow_zero]
      exact Submonoid.one_mem _
    exact Submonoid.pow_mem _ (mapsToUnitMultiple_of_prime_dvd hτ hτ0
      (fun h => hp0 (congrArg Subtype.val h)) (prime_ringCoord z hzm hzd i.1)
      ((prime_ringCoord z hzm hzd i.1).dvd_of_dvd_pow ((dvd_pow_self _ h.ne').trans
        ((Finset.dvd_prod_of_mem (fun j => ringCoord z j.1 ^ e j) (Finset.mem_univ i)).trans hdvd)))
      hτp) _
  · refine ⟨C ((u : z.ring.toSubring) : K) * τ ↑↑u⁻¹, fun d => ?_, ?_, ?_⟩
    · rw [coeff_C_mul]
      exact mul_mem (u : z.ring.toSubring).2 (hτ _ (↑u⁻¹ : z.ring.toSubring).2 d)
    · rw [map_mul, constantCoeff_C, hτ0, ← MulMemClass.coe_mul, Units.mul_inv]
      rfl
    · rw [← mul_assoc, ← map_mul, ← MulMemClass.coe_mul, Units.inv_mul, OneMemClass.coe_one,
        map_one, one_mul]

end Factor

end Singularity.Hartogs
