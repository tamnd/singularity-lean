/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.CotangentHeight
import Singularity.Control.PrimeBranches
import Singularity.Frames.DirectionData
import Singularity.Frames.Hartogs.Descent
import Singularity.Frames.Hartogs.Translate
import Singularity.Frames.PushBallCentreRing
import Singularity.Frames.PushHartogs
import Singularity.Scheme.SncLogRegular

/-!
# Boundary sections of a regular ring chart

Statement P (issue #1432), item PC.7f, step (G19 frame). Let `z` be a ring chart of `K` whose ring is regular local with coordinates `ξ`, and `p ≠ 0` in `z` with `√(p z) = (ξ^1) z`, where `ξ^1` is the product of the monomial coordinates. A flow `τ : K → K⟦σ⟧` that keeps `z` and maps `p` to a unit multiple then maps every boundary section of `p` in `z` to a unit multiple.

* A prime factor of a unit multiple is a unit multiple: if `p = x^n c` with `x ∤ c`, then `τ(x)^n τ(c) = 0` in the domain `(A/x)⟦σ⟧` and `τ(c)` has constant term `c ≠ 0` there.
* The coordinates of `z` are primes and `p` divides a power of `ξ^1`, so a boundary section, which divides a power of `p`, is a unit times a product of monomial coordinates.

## Main results

* `mapsToUnitMultiple_of_prime_dvd`: a prime factor of a unit multiple is a unit multiple.
* `mapsToUnitMultiple_of_isBoundarySection`: `τ` maps boundary sections of `p` in `z` to unit multiples.
* `hasDirectionChart_D4_D5`: (D4), (D5) and the radii at the centre of the pushed chart, from the preservation step, the descent of step (G19e) and the boundary sections.

For example, over `k = 𝔽₂` with `z = k[x, y]_(x, y)`, `ξ = (x, y)`, `p = x^2 y` and `x, y` both monomial, the boundary sections are the `u x^a y^b` with `u` a unit, and a flow with `τ(x) = x` and `τ(y) = y (1 + x X)` maps each of them to a unit multiple.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries

universe u

namespace Singularity.Hartogs

open Charts.ValuedField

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

/-- Each chart coordinate `z_i` is a unit of `ξ` times a boundary section of `p` in `z`: the prime `z_i` divides `p`, a unit times a product of the `ξ_j`, so it divides some `ξ_j`, and the cofactor is a unit of `ξ`. -/
private theorem exists_eq_mul_boundarySection (hp : p ∈ z.ring.toSubring)
    {v₁ : AbsValue k K} {Cc : Chart k K} (hC : IsRegularLocalChart v₁ Cc)
    (hpx : p / ∏ i, Cc.z i ∈ chartRing v₁ Cc) (ξ : LocalSubring K)
    (hξ : (ξ.toSubring : Set K) = chartRing v₁ Cc) (hzξ : z.ring.toSubring ≤ ξ.toSubring)
    (hloc : ∀ f ∈ ξ.toSubring, ∃ a ∈ z.ring.toSubring, ∃ s ∈ z.ring.toSubring, s ≠ 0 ∧
      s⁻¹ ∈ ξ.toSubring ∧ a = s * f) (i : Fin Cc.r) :
    ∃ m, IsBoundarySection z.ring.toSubring p m ∧ ∃ c : ξ.toSubring, IsUnit c ∧ Cc.z i = c * m := by
  classical
  have := hC.model.1.2
  have := hC.isRegularLocalRing_centerRing
  have hpr := prime_ringCoord z hzm hzd
  obtain ⟨n, hn⟩ := exists_dvd_prod_pow z hzrad hp
  obtain ⟨a, hpa⟩ := exists_associated_prod_pow_of_dvd (fun i : {i // z.monomial i = true} => hpr i.1)
    (fun _ => n) hn
  obtain ⟨u, hu⟩ := id hpa
  set B := centerRing v₁.ring hC.model.2
  have hξB : ∀ f, f ∈ ξ.toSubring ↔ f ∈ B := fun f => by
    rw [hC.mem_centerRing_iff, ← hξ]; rfl
  have hzB : ∀ f ∈ z.ring.toSubring, f ∈ B := fun f hf => (hξB f).1 (hzξ hf)
  set ι := Subring.inclusion (show z.ring.toSubring ≤ B.toSubring from hzB)
  obtain ⟨hzy, hcard⟩ := hC.span_eq_and_dim
  have hq := (Algebra.isPrime_and_height_span_image _ hzy hcard {Sum.inl i}).1
  rw [Set.image_singleton, Sum.elim_inl] at hq
  set zi : B := ⟨Cc.z i, hC.mem_centerRing_iff.2 (hC.z_mem i)⟩
  have hzip : Prime zi :=
    (Ideal.span_singleton_prime fun h => hC.z_ne_zero i (congrArg Subtype.val h)).1 hq
  -- `z_i` divides `p`, a unit times `∏ ξ_j ^ a_j`, so it divides some `ξ_j` with `a_j ≠ 0`
  have hzp : zi ∣ ι ⟨p, hp⟩ := by
    refine ⟨⟨p / ∏ j, Cc.z j, hC.mem_centerRing_iff.2 hpx⟩ * ∏ j ∈ Finset.univ.erase i,
      (⟨Cc.z j, hC.mem_centerRing_iff.2 (hC.z_mem j)⟩ : B), Subtype.ext ?_⟩
    rw [MulMemClass.coe_mul, MulMemClass.coe_mul, SubmonoidClass.coe_finsetProd]
    show p = Cc.z i * ((p / ∏ j, Cc.z j) * ∏ j ∈ Finset.univ.erase i, Cc.z j)
    rw [mul_left_comm, Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      div_mul_cancel₀ _ (Finset.prod_ne_zero_iff.2 fun j _ => hC.z_ne_zero j)]
  have hdiv : zi ∣ ∏ j, ι (ringCoord z j.1) ^ a j := by
    simp only [← map_pow, ← map_prod, ← hu, map_mul]
    exact hzp.trans (dvd_mul_right _ _)
  obtain ⟨j, -, hj⟩ := (hzip.dvd_finsetProd_iff _).1 hdiv
  have haj : a j ≠ 0 := fun h => hzip.not_isUnit (isUnit_of_dvd_one (by rwa [h, pow_zero] at hj))
  obtain ⟨e, he⟩ := hzip.dvd_of_dvd_pow hj
  have heK : z.coord j.1 = Cc.z i * e := congrArg Subtype.val he
  have heξ : (e : K) ∈ ξ.toSubring := (hξB _).2 e.2
  have hnu : ∀ w ∈ ξ.toSubring, Cc.z i * w ≠ 1 := fun w hw h => by
    have h1 := congrArg v₁.val h
    rw [map_mul, map_one] at h1
    have hw1 := v₁.mem_ring.1 (hC.mem_ring (show w ∈ chartRing v₁ Cc by rw [← hξ]; exact hw))
    exact (lt_of_le_of_lt (mul_le_of_le_one_right zero_le hw1) (hC.val_z_lt_one i)).ne h1
  -- `ξ_j` is prime in `z` and `z_i` is not a unit of `ξ`, so `e` is a unit of `ξ`
  obtain ⟨α, hα, s, hs, hs0, hsξ, hαs⟩ := hloc _ heξ
  obtain ⟨α', hα', s', hs', hs'0, hs'ξ, hαs'⟩ := hloc _ ((hξB _).2 zi.2)
  have hxa : ringCoord z j.1 ∣ ⟨α', hα'⟩ * ⟨α, hα⟩ := ⟨⟨s' * s, mul_mem hs' hs⟩, Subtype.ext (by
    show α' * α = z.coord j.1 * (s' * s)
    rw [hαs, hαs', heK]; ring)⟩
  obtain ⟨w, hw⟩ := (dvd_pow_self _ haj).trans ((Finset.dvd_prod_of_mem
    (fun j => ringCoord z j.1 ^ a j) (Finset.mem_univ j)).trans hpa.symm.dvd)
  refine ⟨z.coord j.1, ⟨z.coord_mem j.1, 1, w, w.2, by rw [pow_one]; exact congrArg Subtype.val hw⟩, ?_⟩
  rcases (hpr j.1).dvd_or_dvd hxa with ⟨t, ht⟩ | ⟨t, ht⟩
  · have ht' : s' * Cc.z i = Cc.z i * e * t := by
      rw [← hαs', ← heK]; exact congrArg Subtype.val ht
    have hs'e : s' = e * t := mul_right_cancel₀ (hC.z_ne_zero i) (by rw [ht']; ring)
    refine ⟨⟨t * s'⁻¹, mul_mem (hzξ t.2) hs'ξ⟩, IsUnit.of_mul_eq_one ⟨e, heξ⟩ (Subtype.ext ?_), ?_⟩
    · show (t : K) * s'⁻¹ * e = 1
      rw [mul_right_comm, mul_comm (t : K), ← hs'e, mul_inv_cancel₀ hs'0]
    · show Cc.z i = t * s'⁻¹ * z.coord j.1
      rw [heK, show (t : K) * s'⁻¹ * (Cc.z i * e) = Cc.z i * (e * t) * s'⁻¹ by ring, ← hs'e,
        mul_inv_cancel_right₀ hs'0]
  · have ht' : s * e = Cc.z i * e * t := by
      rw [← hαs, ← heK]; exact congrArg Subtype.val ht
    have he0 : (e : K) ≠ 0 := fun h => by
      rw [h, mul_zero] at heK; exact (hpr j.1).ne_zero (Subtype.ext heK)
    have hss : s = Cc.z i * t := mul_right_cancel₀ he0 (by rw [ht']; ring)
    exact absurd (by rw [← mul_assoc, ← hss, mul_inv_cancel₀ hs0]) (hnu _ (mul_mem (hzξ t.2) hsξ))


/-- **(D4), (D5) and the radii at the centre of the pushed chart.** Let `z` be a regular ring chart that is a local ring of the normalized blowup of `R1` along `F0 ∋ p^N`, with `√(p z) = (ξ^1) z`, let `φ = qb(u X)` for a ball `qb` with coordinates `x`, and let the generic translate of `z` for `φ` be the ring of a monomial chart `Cc` with `Cc.R ∩ z[1/p] ⊆ z`. Let `β l = α_l(r_l X)` carry `Cc`, with `r_l` a boundary section among the `v_j`. Then every `β l` keeps `z`; every visible `β l` that is an axis of the ball or comes with the Hartogs data moves `z` visibly; and every `r_l` is a unit times a monomial of `z`. -/
theorem hasDirectionChart_D4_D5 [PerfectField k] (p' : ℕ) [Fact p'.Prime] [CharP k p']
    {R1 : LocalSubring K} (hR1n : ∀ f : K, IsIntegral R1.toSubring f → f ∈ R1.toSubring)
    {F0 : Finset R1.toSubring} {j : R1.toSubring} (hz : IsLocalRingOfNormalizedBlowup R1 F0 j z.ring)
    (hp : p ∈ R1.toSubring ∧ p ≠ 0 ∧ ∃ N : ℕ, ∃ f ∈ F0, (f : K) = p ^ N)
    {σX : Type*} [Finite σX] (qb : K →ₐ[k] MvPowerSeries σX K) (x : σX → K) (mult : σX → Prop)
    [DecidablePred mult] {ιv : Type*} (v : ιv → K) [Algebra.IsSeparable (IntermediateField.adjoin k (Set.range (Sum.elim x v))) K]
    (hqb : (∀ f, constantCoeff (qb f) = f) ∧ (∀ i, x i ≠ 0) ∧ (∀ j, qb (v j) = C (v j)) ∧
      ∀ i, qb (x i) = if mult i then C (x i) * (1 + X i) else C (x i) + X i)
    {u : K} (hu : u ∈ z.ring.toSubring ∧ u ≠ 0) (hφz : PreservesSubring (rescaleFlow u qb) z.ring.toSubring)
    (hφp : MapsToUnitMultiple (rescaleFlow u qb) z.ring.toSubring p) {v₁ : AbsValue k K}
    {Cc : Chart k K} (hC : IsMonomialChart v₁ Cc ∧ IsMonomial v₁ Cc p ∧ p / ∏ i, Cc.z i ∈ chartRing v₁ Cc)
    (hξ : ((genericTranslate (rescaleFlow u qb) z.ring hφz).toSubring : Set K) = chartRing v₁ Cc)
    (hv : ∀ f ∈ chartRing v₁ Cc, ∀ n : ℕ, p ^ n * f ∈ z.ring.toSubring → f ∈ z.ring.toSubring)
    {ι : Type*} (α : ι → (K →+* PowerSeries K)) (r : ι → K) (F : Set ι)
    (hα : ∀ l, (∀ f, PowerSeries.constantCoeff (α l f) = f) ∧ α l u = PowerSeries.C u ∧
      (∀ j, α l (v j) = PowerSeries.C (v j)) ∧ (∃ j, r l = v j) ∧ IsBoundarySection R1.toSubring p (r l) ∧
      (∀ f ∈ R1.toSubring, ∀ e, ∃ n : ℕ,
        p ^ n * PowerSeries.coeff e ((PowerSeries.rescale (r l)).comp (α l) f) ∈ R1.toSubring) ∧
      IsPushCarried v₁ Cc ((PowerSeries.rescale (r l)).comp (α l)))
    (hF : ∀ l ∈ F, IsPushVisible v₁ Cc ((PowerSeries.rescale (r l)).comp (α l)) ∧
      ((∃ i₁, ((PowerSeries.rescale (r l)).comp (α l) (x i₁) = if mult i₁ then
        PowerSeries.C (x i₁) * (1 + PowerSeries.C (r l) * PowerSeries.X) else
        PowerSeries.C (x i₁) + PowerSeries.C (r l) * PowerSeries.X) ∧
        ∀ i ≠ i₁, (PowerSeries.rescale (r l)).comp (α l) (x i) = PowerSeries.C (x i)) ∨
      ∃ (h : K) (Rs : Subring K), Rs ≤ R1.toSubring ∧ h ∈ Rs ∧ h ≠ 0 ∧ (∀ i, x i ∈ Rs) ∧
        (∀ i, mult i → h / x i ∈ Rs) ∧ PreservesSubring (rescaleFlow h qb) Rs ∧
        (∀ f ∈ Rs, ∀ e, PowerSeries.coeff e (α l f) ∈ Rs) ∧ IsBoundarySection R1.toSubring p h ∧
        u / h ∈ chartRing v₁ Cc ∧ v₁.val (u / h) < 1 ∧ r l / h ^ 3 ∈ chartRing v₁ Cc ∧ v₁.val (r l / h ^ 3) < 1)) :
    (∀ l, PreservesRing ((PowerSeries.rescale (r l)).comp (α l)) z.ring.toSubring) ∧
    (∀ l ∈ F, MovesVisiblyIn ((PowerSeries.rescale (r l)).comp (α l)) z.ring.toSubring
      {m | IsBoundarySection z.ring.toSubring p m}) ∧
    ∀ l, ∃ (a₁ a₂ : Fin z.d → ℕ) (c : z.ring.toSubring), IsUnit c ∧ r l * z.mono a₂ = c * z.mono a₁ := by
  classical
  obtain ⟨hpR, hp0, hpF⟩ := hp
  obtain ⟨hq0, hx0, hqv, hqx⟩ := hqb
  obtain ⟨hC', hpC, hpx⟩ := hC
  set ξ := genericTranslate (rescaleFlow u qb) z.ring hφz
  have hmemξ : ∀ g, g ∈ ξ.toSubring ↔ g ∈ chartRing v₁ Cc := fun g => by rw [← SetLike.mem_coe, hξ]
  have hzξ : z.ring.toSubring ≤ ξ.toSubring := le_genericTranslate
  have hzC : (z.ring.toSubring : Set K) ⊆ chartRing v₁ Cc := fun f hf => (hmemξ f).1 (hzξ hf)
  have hR1z : R1.toSubring ≤ z.ring.toSubring := hz.2.2.1.1
  obtain ⟨α₀, hα₀⟩ : ∃ α₀ : ι → K →ₐ[k] MvPowerSeries Unit K, ∀ l f, α₀ l f = α l f :=
    ⟨fun l => toAlgHomOfPerfectField (k := k) (hα l).1 p', fun _ _ => rfl⟩
  have hα₀0 : ∀ l f, constantCoeff (α₀ l f) = f := fun l f => by rw [hα₀]; exact (hα l).1 f
  have hcoe : ∀ l f d, coeff d (rescaleFlow (r l) (α₀ l) f) =
      PowerSeries.coeff (d ()) ((PowerSeries.rescale (r l)).comp (α l) f) := fun l f d => by
    rw [coeff_rescaleFlow, hα₀, ← PowerSeries.coeff_def rfl, RingHom.comp_apply,
      PowerSeries.coeff_rescale, Finsupp.degree_eq_sum, Fintype.sum_unique]
  have hα' : ∀ l f, rescaleFlow (r l) (α₀ l) f = (PowerSeries.rescale (r l)).comp (α l) f :=
    fun l f => MvPowerSeries.ext fun d => by rw [hcoe, PowerSeries.coeff_def (s := d) rfl]
  have hD4 := fun l => preservesRing_of_isPushCarried p' hR1n hz hpR hp0 hpF hC' hpC hzC hv
    (fun f => by rw [← hα' l f]; exact constantCoeff_rescaleFlow _ (hα₀0 l) f) (hα l).2.2.2.2.2.1
    (hα l).2.2.2.2.2.2
  -- the chart coordinates, unit multiples over `ξ` of boundary sections of `z`
  have hM' : ∀ m' ∈ Set.range Cc.z, ∃ m ∈ {m | IsBoundarySection z.ring.toSubring p m},
      ∃ c : ξ.toSubring, IsUnit c ∧ m' = c * m := by
    rintro _ ⟨i, rfl⟩
    refine exists_eq_mul_boundarySection z hzm hzd hzrad (hR1z hpR) hC'.toIsRegularLocalChart hpx ξ hξ
      hzξ (fun f hf => ?_) i
    obtain ⟨a, b, hb, hab⟩ := mem_genericTranslate.1 hf
    exact ⟨a, a.2, b, b.2, fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact Ideal.zero_mem _),
      inv_mem_genericTranslate hb, hab⟩
  have hunit : ∀ g : ξ.toSubring, v₁.val g = 1 → IsUnit g := fun g h1 =>
    IsUnit.of_mul_eq_one ⟨(g : K)⁻¹, (hmemξ _).2 (inv_mem_chartRing ((hmemξ _).1 g.2) h1)⟩
      (Subtype.ext (mul_inv_cancel₀ fun h0 => by rw [h0, map_zero] at h1; exact zero_ne_one h1))
  have hmax : ∀ a ∈ z.ring.toSubring, ∀ h : K, ∀ m : ℕ, h ≠ 0 → IsBoundarySection R1.toSubring p h →
      a / h ^ m ∈ chartRing v₁ Cc → v₁.val (a / h ^ m) < 1 → a / h ^ m ∈ maxSet z.ring := by
    rintro a ha h m h0 ⟨-, n, c, hc, hpn⟩ haC ha1
    have hz' : a / h ^ m ∈ z.ring.toSubring := hv _ haC (n * m) (by
      rw [pow_mul, hpn, mul_pow, mul_comm (h ^ m), mul_assoc, ← mul_div_assoc,
        mul_div_cancel_left₀ _ (pow_ne_zero m h0)]
      exact mul_mem (pow_mem (hR1z hc) m) ha)
    by_contra hm
    obtain ⟨hb0, hinv⟩ := ne_zero_and_inv_mem_of_not_mem_maxSet hz' hm
    have h2 := congrArg v₁.val (mul_inv_cancel₀ hb0)
    rw [map_mul, map_one] at h2
    exact (lt_of_le_of_lt (mul_le_of_le_one_right zero_le
      (v₁.mem_ring.1 (hC'.mem_ring (hzC hinv)))) ha1).ne h2
  refine ⟨fun l => (hD4 l).1, fun l hl => ?_, fun l => ?_⟩
  · obtain ⟨-, hαu, hαv, ⟨jr, hjr⟩, -, -, hcar⟩ := hα l
    obtain ⟨⟨e, he, hvis⟩, hsplit⟩ := hF l hl
    have hαz : PreservesSubring (rescaleFlow (r l) (α₀ l)) z.ring.toSubring := fun f hf d => by
      rw [hcoe]; exact (hD4 l).1 f hf _
    have hαξ : PreservesSubring (rescaleFlow (r l) (α₀ l)) ξ.toSubring := fun f hf d => by
      rw [hcoe, hmemξ]; exact hcar.1 f ((hmemξ f).1 hf) _
    have hφr : rescaleFlow u qb (r l) = C (r l) := by rw [hjr]; exact rescaleFlow_eq_C u (hqv jr)
    have hαu' : rescaleFlow (r l) (α₀ l) u = C u := rescaleFlow_eq_C _ (by rw [hα₀]; exact hαu)
    -- the substitution `g` is `≡ X` modulo `m_z`: exactly `X` on an axis, by step (G19d) otherwise
    have hgX : ∀ i d, coeff d (commuteSubst (rescaleFlow u qb) (rescaleFlow (r l) (α₀ l)) x
        (fun i => if mult i then u * x i else u) i - X (Sum.inr i)) ∈ maxSet z.ring := by
      rcases hsplit with ⟨i₁, hγ1, hγ2⟩ | ⟨h, Rs, hRs, hh, hh0, hxR, hxh, hqR, hαR, hhb, huh, huh1,
        hrh, hrh1⟩
      · intro i d
        have hφx := rescaleFlow_eq_add_C_mul_X hqx u i
        have hαx : rescaleFlow (r l) (α₀ l) (x i) = if i = i₁ then (if mult i then
            C (x i) * (1 + C (r l) * X ()) else C (x i) + C (r l) * X ()) else C (x i) := by
          by_cases hi : i = i₁
          · subst hi; rw [ite_eq_left rfl]; exact (hα' l _).trans hγ1
          · rw [ite_eq_right hi]; exact (hα' l _).trans (hγ2 i hi)
        have hE : doubleExpand (rescaleFlow (r l) (α₀ l)) (rescaleFlow u qb) (x i) -
            rename (Function.Embedding.inl : Unit ↪ Unit ⊕ σX) (rescaleFlow (r l) (α₀ l) (x i)) =
            X (Sum.inr i) * rename (Function.Embedding.inl : Unit ↪ Unit ⊕ σX)
              (rescaleFlow (r l) (α₀ l) (if mult i then u * x i else u)) := by
          split_ifs at hφx hαx ⊢ <;>
            simp only [doubleExpand_apply, hαx, hφx, hφr, hαu', map_mul, map_add, map_one,
              extendCoeffwise_C_eq_rename, extendCoeffwise_X, RingHom.coe_coe, rename_C, rename_X,
              Function.Embedding.inl_apply, Function.Embedding.inr_apply] <;> ring
        rw [commuteSubst, hE, mul_assoc, ← map_mul, MvPowerSeries.mul_inv_cancel _ (by
          rw [constantCoeff_rescaleFlow _ (hα₀0 l)]; split_ifs; exacts [mul_ne_zero hu.2 (hx0 i), hu.2]),
          map_one, mul_one, sub_self, map_zero]
        exact zero_mem_maxSet _
      · have h1 := hmax u hu.1 h 1 hh0 hhb (by rwa [pow_one]) (by rwa [pow_one])
        rw [pow_one] at h1
        exact coeff_commuteSubst_sub_X_mem z.ring (hRs.trans hR1z) qb (α₀ l) hq0 (hα₀0 l) x mult hx0 hqx
          hh hh0 hu.2 hxR hxh hqR (fun f hf d => by
            rw [hα₀, ← PowerSeries.coeff_def rfl]; exact hαR f hf _) (by rw [hα₀]; exact hαu)
          (show qb (r l) = C (r l) by rw [hjr]; exact hqv jr) h1
          (hmax (r l) (hR1z (hα l).2.2.2.2.1.1) h 3 hh0 hhb hrh hrh1)
    have hvisξ : CriterionB.MovesVisibly (restrictFlow (rescaleFlow (r l) (α₀ l)) hαξ)
        {m : ξ.toSubring | (m : K) ∈ Set.range Cc.z} := by
      refine ⟨Finsupp.single () e, Finsupp.single_ne_zero.2 (by omega), ?_⟩
      rcases hvis with ⟨f, hf, hfv⟩ | ⟨i, hiv⟩
      · exact Or.inl ⟨⟨f, (hmemξ f).2 hf⟩, hunit _ (by
          show v₁.val (coeff _ (rescaleFlow (r l) (α₀ l) f)) = 1
          rwa [hcoe, Finsupp.single_eq_same])⟩
      · refine Or.inr ⟨⟨Cc.z i, (hmemξ _).2 (hC'.z_mem i)⟩, ⟨i, rfl⟩,
          ⟨_, (hmemξ _).2 (hcar.2 i e)⟩, hunit _ hiv, Subtype.ext ?_⟩
        show coeff _ (rescaleFlow (r l) (α₀ l) (Cc.z i)) = _ / Cc.z i * Cc.z i
        rw [hcoe, Finsupp.single_eq_same, div_mul_cancel₀ _ (hC'.z_ne_zero i)]
    have hIU : ∀ c : z.ring.toSubring, IsUnit c → IsUnitIn (z.ring.toSubring : Set K) c := fun c hc =>
      ⟨c.2, ne_zero_and_inv_mem_of_not_mem_maxSet c.2 (coe_not_mem_maxSet_of_isUnit hc)⟩
    obtain ⟨d, hd, ⟨f, hf⟩ | ⟨m, hm, c, hc, hcm⟩⟩ :=
      movesVisibly_of_movesVisibly_genericTranslate z.ring qb (α₀ l) hq0 (hα₀0 l) x mult
        hx0 hqx hu.2 hgX v hqv (fun j => by rw [hα₀]; exact hαv j) hφz hαz
        {m | IsBoundarySection z.ring.toSubring p m} (Set.range Cc.z) (fun m hm => ⟨hm.1, fun h0 => by
          obtain ⟨-, n, c, -, hpn⟩ := hm
          exact pow_ne_zero n hp0 (by rw [hpn, h0, zero_mul]),
          mapsToUnitMultiple_of_isBoundarySection z hzm hzd hzrad hp0 (hR1z hpR) hφz
            (constantCoeff_rescaleFlow u hq0) hφp hm, by
          obtain ⟨U, hU, hU0, hβU⟩ := (hD4 l).2 m hm
          exact ⟨U, fun d => by rw [← PowerSeries.coeff_def rfl]; exact hU _, hU0,
            (hα' l m).trans hβU⟩⟩) ξ rfl hαξ hM' hvisξ
    · exact ⟨d (), fun h => hd (Finsupp.ext fun _ => h), Or.inl ⟨f, f.2, by
        rw [← hcoe l f d]; exact hIU _ hf⟩⟩
    · exact ⟨d (), fun h => hd (Finsupp.ext fun _ => h), Or.inr ⟨m, m.2, hm, c, hIU c hc, by
        rw [← hcoe l m d]; exact congrArg Subtype.val hcm⟩⟩
  · -- the radius `r_l`, a boundary section, is a unit times a product of monomial coordinates
    obtain ⟨hbR, m, c, hcR, hpm⟩ := (hα l).2.2.2.2.1
    obtain ⟨n, hn⟩ := exists_dvd_prod_pow z hzrad (hR1z hpR)
    have hbp : (⟨r l, hR1z hbR⟩ : z.ring.toSubring) ∣ ⟨p, hR1z hpR⟩ ^ m :=
      ⟨⟨c, hR1z hcR⟩, Subtype.ext (by rw [SubmonoidClass.coe_pow, MulMemClass.coe_mul]; exact hpm)⟩
    obtain ⟨e, w, hw⟩ := exists_associated_prod_pow_of_dvd
      (fun i : {i // z.monomial i = true} => prime_ringCoord z hzm hzd i.1) (fun _ => n * m)
      (hbp.trans ((pow_dvd_pow_of_dvd hn m).trans (Eq.dvd (by
        rw [← Finset.prod_pow]; simp only [← pow_mul]))))
    refine ⟨fun i => if h : z.monomial i = true then e ⟨i, h⟩ else 0, 0, ↑w⁻¹, (w⁻¹).isUnit, ?_⟩
    have hb : r l = _ := congrArg Subtype.val ((Units.eq_mul_inv_iff_mul_eq w).2 hw)
    rw [MulMemClass.coe_mul, SubmonoidClass.coe_finsetProd] at hb
    simp only [RingChart.mono, Pi.zero_apply, pow_zero, ite_self, Finset.prod_const_one, mul_one]
    rw [hb, ← Finset.prod_filter, Finset.prod_subtype (Finset.univ.filter fun i =>
      z.monomial i = true) (p := fun i => z.monomial i = true) (fun i => by simp)]
    exact (mul_comm _ _).trans (congrArg _ (Finset.prod_congr rfl fun i _ => by
      rw [dite_eq_left i.2, SubmonoidClass.coe_pow]; rfl))

end Factor

end Singularity.Hartogs
