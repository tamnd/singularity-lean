/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.ClosureBadInvariant
import Singularity.Frames.MaxGaussFlow

/-!
# Stability of the bad ideal of the closure of a point

For Statement P (node SG0V10110G), leaf L9 of the closure frames, on issue #1432. Let `A` be a link frame over an F-finite field `k` of characteristic `p`, `ξ` a point of `X`, `Y` its closure and `b` the bad ideal of `Y`. We assume that the ideal `I_Y` is invariant and that every flow `θ_i` sends the maximal ideal of `𝒪_{X,ξ}` to series with coefficients in it. Both hold when `ξ` is the kernel point of a point of the link that is maximal in its level fibre.

The axes of a torus expansion keep the local rings, the boundary and `I_Y`, so they keep the stalks of `b`, and `b` is invariant. The support of `b` meets the complement of the boundary at the singular points of `Y`, so `b` itself is not stable. The ideal `b + π^M` is stable for every `M`: its support lies in the boundary, and the flows rescaled by a generator `g` of `π_x` keep its stalks. For the part `b_x` this is the previous step once the rescaled flows keep `I_{Y,x}`. At a specialization `x` of `ξ` the stalk `I_{Y,x}` is the preimage of the maximal ideal of `𝒪_{X,ξ}`, and the coefficient `g^(N n) θ_{i,n}(F)` lies in `𝒪_{X,x}` by integrality and in the maximal ideal at `ξ` by the assumption on the flows. For the part `(g)^M` it is the divisibility of the rescaled flows by `g`.

Finally the kernel point of a point `m` of the link is off the boundary, so it is off the support of `b`, and `|b|_m > 0`. Hence `e^(-M) < |b|_m` for some `M`.

## Main results

* `Singularity.LinkFrame.isInvariant_closureBadIdeal`: the bad ideal of the closure is invariant.
* `Singularity.LinkFrame.isStable_closureBadIdeal_sup_boundary_pow`: the ideal `b + π^M` is stable.
* `Singularity.LinkFrame.exists_exp_neg_lt_idealNorm_closureBadIdeal`: for the kernel point of a point `m` of the link, some `M` has `e^(-M) < |b|_m`.
* `Singularity.LinkFrame.IsMaximalInFibre.isStable_closureBadIdeal_sup_boundary_pow`: stability for the kernel point of a maximal point.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory IsLocalRing PowerSeries

universe u

namespace Singularity

namespace LinkFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} {p : ℕ} [Fact p.Prime] [CharP k p]

/-- **The bad ideal of the closure is invariant.** Let the ideal of the closure of `ξ` be invariant. The axes of a torus expansion keep the local rings, the boundary and the ideal of the closure, so they keep the stalks of the bad ideal (`coeffsIn_stalkIdeal_closureBadIdeal`), and `IsTorusExpansion.isInvariant_map` applies. -/
theorem isInvariant_closureBadIdeal (hk : IsFFiniteField k p) {ξ : A.X}
    (hY : A.IsInvariant (componentIdeal {ξ})) : A.IsInvariant (A.closureBadIdeal ξ) := by
  obtain ⟨τ, hτ⟩ := A.exists_isTorusExpansion
  have hI : ∀ (i : Fin A.rank) (z : A.X), ∀ F ∈ stalkIdeal (A.closureBadIdeal ξ) z,
      CoeffsIn (stalkIdeal (A.closureBadIdeal ξ) z)
        ((torusAxis i).comp τ (algebraMap _ A.X.functionField F)) := fun i z F hF =>
    A.coeffsIn_stalkIdeal_closureBadIdeal hk _ (hτ.constantCoeff_axis i)
      (hτ.coeffsIn_top_stalk i z)
      (fun a ha => hτ.coeffsIn_stalkIdeal A.isStable_boundary.1 i z ha)
      (fun a ha => hτ.coeffsIn_stalkIdeal hY i z ha) hF
  have h := hτ.isInvariant_map (ρ := 𝟙 A.X) (RingHom.id _)
    (fun z f => by erw [stalkMap_id_apply]; rfl) (fun i => (torusAxis i).comp τ)
    (fun i q => by rw [PowerSeries.map_id]; rfl) (A.closureBadIdeal ξ) hI
  rwa [Scheme.IdealSheafData.map_id] at h

/-- The rescaled flows keep the stalks of the ideal of the closure of `ξ`, if the flows keep the maximal ideal of the local ring at `ξ`. Let `θ_i` be integral of level `N` and read at `x`, with `π_x = (g)`, and let `F` be in the stalk of `I_Y` at `x`. If `ξ` specializes to `x`, that stalk is the preimage of the maximal ideal at `ξ`, and `g^(N n) θ_{i,n}(F)` is the image of an element of `𝒪_{X,x}` whose image at `ξ` is a multiple of `θ_{i,n}(F)`. Otherwise the stalk is the unit ideal. -/
theorem coeffsIn_rescale_componentIdeal_singleton {ξ : A.X}
    (hYflow : ∀ (i : Fin A.chainLength), ∀ F ∈ maximalIdeal (A.X.presheaf.stalk ξ),
      CoeffsIn (maximalIdeal (A.X.presheaf.stalk ξ)) (A.flow i (algebraMap _ A.X.functionField F)))
    {i : Fin A.chainLength} {N : ℕ} (hN : A.IsIntegralFlow i N) (x : A.X) (hx : x ∈ A.Dom i)
    {g : A.X.presheaf.stalk x} (hg : stalkIdeal A.boundary x = Ideal.span {g})
    {F : A.X.presheaf.stalk x} (hF : F ∈ stalkIdeal (componentIdeal {ξ}) x) :
    CoeffsIn (stalkIdeal (componentIdeal {ξ}) x)
      (rescale (algebraMap _ A.X.functionField g ^ N) (A.flow i (algebraMap _ _ F))) := by
  intro n
  obtain ⟨y, hy⟩ := hN.2 x (mem_dom_iff.1 hx) g hg F n
  refine ⟨y, ?_, by rw [coeff_rescale, ← pow_mul, hy]⟩
  by_cases hξx : ξ ⤳ x
  · rw [stalkIdeal_componentIdeal_singleton hξx] at hF ⊢
    simp only [generizationPrime, Ideal.mem_comap] at hF ⊢
    obtain ⟨z, hz, hze⟩ := hYflow i _ hF n
    rw [algebraMap_stalkSpecializes] at hze
    have e : (A.X.presheaf.stalkSpecializes hξx).hom y =
        (A.X.presheaf.stalkSpecializes hξx).hom g ^ (N * n) * z :=
      IsFractionRing.injective _ A.X.functionField (by
        simp only [map_mul, map_pow, algebraMap_stalkSpecializes]
        rw [hze, hy])
    rw [e]
    exact Ideal.mul_mem_left _ _ hz
  · rw [stalkIdeal_eq_top_of_notMem]
    · exact Submodule.mem_top
    · rwa [← SetLike.mem_coe, coe_support_componentIdeal_singleton,
        ← specializes_iff_mem_closure]

/-- The rescaled flows keep the stalks of `b + π^M`. Let `θ_i` be integral of level `N` and read at `x`, with `π_x = (g)`, so that the stalk is `b_x + (g)^M`. The rescaled flow keeps `𝒪_{X,x}`, sends `g` to a multiple of `g` since the boundary is stable and `𝒪_{X,x}` is normal, and keeps the stalk of the ideal of the closure (`coeffsIn_rescale_componentIdeal_singleton`). So it keeps `b_x` (`coeffsIn_stalkIdeal_closureBadIdeal`) and `(g)^M`. -/
theorem coeffsIn_rescale_closureBadIdeal_sup (hk : IsFFiniteField k p) {ξ : A.X}
    (hYflow : ∀ (i : Fin A.chainLength), ∀ F ∈ maximalIdeal (A.X.presheaf.stalk ξ),
      CoeffsIn (maximalIdeal (A.X.presheaf.stalk ξ)) (A.flow i (algebraMap _ A.X.functionField F)))
    {i : Fin A.chainLength} {N : ℕ} (hN : A.IsIntegralFlow i N) (x : A.X) (hx : x ∈ A.Dom i)
    {g : A.X.presheaf.stalk x} (hg : stalkIdeal A.boundary x = Ideal.span {g}) (M : ℕ)
    {F : A.X.presheaf.stalk x} (hF : F ∈ stalkIdeal (A.closureBadIdeal ξ ⊔ A.boundary ^ M) x) :
    CoeffsIn (stalkIdeal (A.closureBadIdeal ξ ⊔ A.boundary ^ M) x)
      (rescale (algebraMap _ A.X.functionField g ^ N) (A.flow i (algebraMap _ _ F))) := by
  set Θ := (rescale (algebraMap (A.X.presheaf.stalk x) A.X.functionField g ^ N)).comp
    (A.flow i)
  have hcoeff : ∀ q m, coeff m (Θ q) = algebraMap _ _ g ^ (N * m) * coeff m (A.flow i q) :=
    fun q m => by rw [RingHom.comp_apply, coeff_rescale, ← pow_mul]
  have htop : ∀ r, CoeffsIn (⊤ : Ideal (A.X.presheaf.stalk x)) (Θ (algebraMap _ _ r)) :=
    fun r m => by
      obtain ⟨y, hy⟩ := hN.2 x (mem_dom_iff.1 hx) g hg r m
      exact ⟨y, Submodule.mem_top, by rw [hcoeff, hy]⟩
  have hgg : CoeffsIn (Ideal.span {g}) (Θ (algebraMap _ _ g)) := by
    intro m
    rcases m.eq_zero_or_pos with rfl | hm
    · exact ⟨g, Ideal.mem_span_singleton_self g, by
        rw [hcoeff, Nat.mul_zero, pow_zero, one_mul, coeff_zero_eq_constantCoeff_apply,
          A.constantCoeff_flow]⟩
    have := A.isIntegrallyClosed x
    obtain ⟨y, hy, hyi⟩ := hN.exists_isIntegralOverIdeal_coeff A.isStable_boundary hx hg
      (hg ▸ Ideal.mem_span_singleton_self g) hm
    have hmem := Algebra.isIntegralOverIdeal_iff_mem_integralClosurePow.1 hyi
    rw [hg, Algebra.integralClosurePow_span_singleton (ne_zero_of_stalkIdeal_boundary_eq hg),
      pow_one] at hmem
    exact ⟨y, hmem, by rw [hcoeff, hy]⟩
  have hπ : ∀ a ∈ Ideal.span {g}, CoeffsIn (Ideal.span {g}) (Θ (algebraMap _ _ a)) :=
    fun a ha => coeffsIn_span_of_forall Θ htop (fun μ hμ => by
      rw [Set.mem_singleton_iff.1 hμ]
      exact hgg) ha
  change CoeffsIn _ (Θ (algebraMap _ _ F))
  rw [stalkIdeal_sup, stalkIdeal_pow, hg] at hF ⊢
  obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.1 hF
  rw [map_add, map_add]
  refine (CoeffsIn.mono le_sup_left ?_).add (CoeffsIn.mono le_sup_right ?_)
  · refine A.coeffsIn_stalkIdeal_closureBadIdeal hk Θ
      (constantCoeff_rescale_comp _ _ (A.constantCoeff_flow i)) htop (fun a ha => ?_)
      (fun a ha => coeffsIn_rescale_componentIdeal_singleton hYflow hN x hx hg ha) ha
    rw [hg] at ha ⊢
    exact hπ a ha
  · exact coeffsIn_pow_of_forall Θ htop hπ M hc

/-- **The ideal `b + π^M` is stable.** Let every flow be integral, the ideal of the closure of `ξ` invariant and the maximal ideal of the local ring at `ξ` kept by the flows. The ideal `b + π^M` is invariant (`isInvariant_closureBadIdeal` and the stability of the boundary), its support lies in the boundary, and the rescaled flows keep its stalks (`coeffsIn_rescale_closureBadIdeal_sup`), so `isStable_of_coeffsIn_lift` applies to the identity of `X`. -/
theorem isStable_closureBadIdeal_sup_boundary_pow (hk : IsFFiniteField k p)
    (hint : ∀ i, ∃ N, A.IsIntegralFlow i N) {ξ : A.X}
    (hYinv : A.IsInvariant (componentIdeal {ξ}))
    (hYflow : ∀ (i : Fin A.chainLength), ∀ F ∈ maximalIdeal (A.X.presheaf.stalk ξ),
      CoeffsIn (maximalIdeal (A.X.presheaf.stalk ξ)) (A.flow i (algebraMap _ A.X.functionField F)))
    (M : ℕ) : A.IsStable (A.closureBadIdeal ξ ⊔ A.boundary ^ M) := by
  have hpb : ∀ z, pullbackIdealAt (𝟙 A.X) (A.closureBadIdeal ξ ⊔ A.boundary ^ M) z =
      stalkIdeal (A.closureBadIdeal ξ ⊔ A.boundary ^ M) z := fun z => by
    rw [pullbackIdealAt, Scheme.Hom.stalkMap_id]
    erw [CommRingCat.hom_id, Ideal.map_id]
    rfl
  refine isStable_of_coeffsIn_lift A.isStable_top A.isNormalizedBlowup_id_top (RingHom.id _)
    (fun z => RingHom.ext fun f => by
      rw [RingHom.comp_apply, RingHom.comp_apply]
      erw [stalkMap_id_apply]
      rfl)
    A.flow (fun i q => by rw [PowerSeries.map_id]; rfl)
    ((isInvariant_closureBadIdeal hk hYinv).sup (A.isStable_boundary.pow M).1)
    (fun y hy => support_pow_subset _ M (Scheme.IdealSheafData.support_antitone le_sup_right hy))
    fun i => ?_
  obtain ⟨N, hN⟩ := hint i
  refine ⟨N, hN, fun z hz g hg F hF => ?_⟩
  rw [hpb] at hF ⊢
  erw [stalkMap_id_apply]
  exact coeffsIn_rescale_closureBadIdeal_sup hk hYflow hN z hz hg M hF

/-- **The bad ideal of the closure of the kernel point has positive norm.** The kernel point of `m` is off the boundary, so it is off the support of the bad ideal of its closure. -/
theorem idealNorm_closureBadIdeal_kernelPoint_pos (m : A.Link) :
    0 < m.idealNorm (A.closureBadIdeal m.kernelPoint) :=
  (m.idealNorm_nonneg _).lt_of_ne fun h => notMem_support_closureBadIdeal
    (kernelPoint_notMem_boundary m) ((m.idealNorm_eq_zero_iff_kernelPoint_mem _).1 h.symm)

/-- **A level below the norm of the bad ideal.** For a point `m` of the link, some `M` has `e^(-M) < |b|_m`, where `b` is the bad ideal of the closure of the kernel point of `m`: take `M > -log |b|_m`. -/
theorem exists_exp_neg_lt_idealNorm_closureBadIdeal (m : A.Link) :
    ∃ M : ℕ, Real.exp (-(M : ℝ)) < m.idealNorm (A.closureBadIdeal m.kernelPoint) := by
  have h := idealNorm_closureBadIdeal_kernelPoint_pos m
  obtain ⟨M, hM⟩ := exists_nat_gt (-Real.log (m.idealNorm (A.closureBadIdeal m.kernelPoint)))
  exact ⟨M, (Real.lt_log_iff_exp_lt h).1 (by linarith)⟩

/-- **Stability at a maximal point.** Let `m` be maximal in its level fibre and every flow integral. For the kernel point of `m`, the ideal of its closure is invariant and the flows keep the maximal ideal of its local ring, so `b + π^M` is stable. -/
theorem IsMaximalInFibre.isStable_closureBadIdeal_sup_boundary_pow {m : A.Link}
    (hm : IsMaximalInFibre m) (hk : IsFFiniteField k p) (hint : ∀ i, ∃ N, A.IsIntegralFlow i N)
    (M : ℕ) : A.IsStable (A.closureBadIdeal m.kernelPoint ⊔ A.boundary ^ M) :=
  LinkFrame.isStable_closureBadIdeal_sup_boundary_pow hk hint hm.isInvariant_vanishingIdeal
    (fun i _ hF => hm.coeffsIn_maximalIdeal_flow i hF) M

end LinkFrame

end Singularity
