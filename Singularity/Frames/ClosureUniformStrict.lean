/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.ClosureBadStable
import Singularity.Frames.ClosureUniform

/-!
# The uniform neighbourhood at a maximal point

For Statement P (node SG0V10110G), item P8 step L13c of the closure frames, on issue #1432. Step L13b gives control on a neighbourhood of the level fibre of `m` from a stable ideal `c` of `A_V` with `|c| < 1` over `m`. Here `m` is maximal in its level fibre, `b` is the bad ideal of the closure of the kernel point `ξ` of `m`, and `y` is the point of `V` over `ξ`. We show that `c = I_{closure y} + π_V` is such an ideal, so only the goodness of `σ` where `|c| < 1` is left.

## The proof

The ideal `I_{closure y} + π_V` is stable on `A_V` by the argument of leaf L9 for `b + π^M`. It is invariant, since the ideal of the closure of `y` is (step (6t)) and the boundary is. Its support lies in the boundary. At a point `x` with `π_x = (g)`, the rescaled flows keep the stalk of `I_{closure y}`, since the flows of `A_V` keep the maximal ideal at `y` (step (6t)), and they keep `(g)`, since the boundary is stable and `𝒪_x` is normal. The flows of `A_V` are integral: they are the flows of the frame on `Y`, restricted to `V`.

Let `u` be a point of the link of `A_V` over `m`. The map `V ⟶ X` is injective over the complement of the boundary, and it sends the kernel point of `u` to `ξ`, which is off the boundary. So the kernel point of `u` is `y`. It specializes to the centre of `u`, so `|I_{closure y}|_u < 1`, and `|π_V|_u = e^(-1)`. Hence `|c|_u < 1`.

## Main results

* `LinkFrame.isStable_componentIdeal_singleton_sup_boundary`: on any frame, `I_{closure ξ} + π` is stable when the closure of `ξ` is invariant and the flows keep the maximal ideal at `ξ`.
* `LinkFrame.IsStableLogResolution.isStable_componentIdeal_sup_boundary_localFrame`: `I_{closure y} + π_V` is stable on `A_V`.
* `LinkFrame.IsStableLogResolution.idealNorm_componentIdeal_sup_lt_one`: `|I_{closure y} + π_V|_u < 1` at every point `u` over `m`.
* `LinkFrame.IsStableLogResolution.exists_controlsAt_nhds_levelFibre_of_isMaximalInFibre`: step L13b for this `c`.
-/

open AlgebraicGeometry CategoryTheory IsLocalRing PowerSeries

universe u

namespace Singularity

namespace LinkFrame

variable {k : Type u} [Field k]

section Frame

variable {B : LinkFrame.{u} k}

/-- The rescaled flows keep the stalks of `I_{closure ξ} + π`. Let `θ_i` be integral of level `N` and read at `x`, with `π_x = (g)`, so that the stalk is `I_{closure ξ, x} + (g)`. The rescaled flow keeps `𝒪_{X,x}` and sends `g` into `(g)`, since the boundary is stable and `𝒪_{X,x}` is normal. It keeps the stalk of `I_{closure ξ}` (`coeffsIn_rescale_componentIdeal_singleton`). -/
theorem coeffsIn_rescale_componentIdeal_singleton_sup {ξ : B.X}
    (hYflow : ∀ (i : Fin B.chainLength), ∀ F ∈ maximalIdeal (B.X.presheaf.stalk ξ),
      CoeffsIn (maximalIdeal (B.X.presheaf.stalk ξ)) (B.flow i (algebraMap _ B.X.functionField F)))
    {i : Fin B.chainLength} {N : ℕ} (hN : B.IsIntegralFlow i N) (x : B.X) (hx : x ∈ B.Dom i)
    {g : B.X.presheaf.stalk x} (hg : stalkIdeal B.boundary x = Ideal.span {g})
    {F : B.X.presheaf.stalk x} (hF : F ∈ stalkIdeal (componentIdeal {ξ} ⊔ B.boundary) x) :
    CoeffsIn (stalkIdeal (componentIdeal {ξ} ⊔ B.boundary) x)
      (rescale (algebraMap _ B.X.functionField g ^ N) (B.flow i (algebraMap _ _ F))) := by
  set Θ := (rescale (algebraMap (B.X.presheaf.stalk x) B.X.functionField g ^ N)).comp
    (B.flow i)
  have hcoeff : ∀ q n, coeff n (Θ q) = algebraMap _ _ g ^ (N * n) * coeff n (B.flow i q) :=
    fun q n => by rw [RingHom.comp_apply, coeff_rescale, ← pow_mul]
  have htop : ∀ r, CoeffsIn (⊤ : Ideal (B.X.presheaf.stalk x)) (Θ (algebraMap _ _ r)) :=
    fun r n => by
      obtain ⟨z, hz⟩ := hN.2 x (mem_dom_iff.1 hx) g hg r n
      exact ⟨z, Submodule.mem_top, by rw [hcoeff, hz]⟩
  have hgg : CoeffsIn (Ideal.span {g}) (Θ (algebraMap _ _ g)) := by
    intro n
    rcases n.eq_zero_or_pos with rfl | hn
    · exact ⟨g, Ideal.mem_span_singleton_self g, by
        rw [hcoeff, Nat.mul_zero, pow_zero, one_mul, coeff_zero_eq_constantCoeff_apply,
          B.constantCoeff_flow]⟩
    have := B.isIntegrallyClosed x
    obtain ⟨z, hz, hzi⟩ := hN.exists_isIntegralOverIdeal_coeff B.isStable_boundary hx hg
      (hg ▸ Ideal.mem_span_singleton_self g) hn
    have hmem := Algebra.isIntegralOverIdeal_iff_mem_integralClosurePow.1 hzi
    rw [hg, Algebra.integralClosurePow_span_singleton (ne_zero_of_stalkIdeal_boundary_eq hg),
      pow_one] at hmem
    exact ⟨z, hmem, by rw [hcoeff, hz]⟩
  change CoeffsIn _ (Θ (algebraMap _ _ F))
  rw [stalkIdeal_sup, hg] at hF ⊢
  obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.1 hF
  rw [map_add, map_add]
  refine (CoeffsIn.mono le_sup_left ?_).add (CoeffsIn.mono le_sup_right ?_)
  · exact coeffsIn_rescale_componentIdeal_singleton hYflow hN x hx hg ha
  · exact coeffsIn_span_of_forall Θ htop (fun μ hμ => by
      rw [Set.mem_singleton_iff.1 hμ]
      exact hgg) hc

/-- **The ideal `I_{closure ξ} + π` is stable.** Let every flow be integral, the ideal of the closure of `ξ` invariant and the maximal ideal of the local ring at `ξ` kept by the flows. The ideal is invariant, its support lies in the boundary, and the rescaled flows keep its stalks (`coeffsIn_rescale_componentIdeal_singleton_sup`), so `isStable_of_coeffsIn_lift` applies to the identity of `X`. -/
theorem isStable_componentIdeal_singleton_sup_boundary (hint : ∀ i, ∃ N, B.IsIntegralFlow i N)
    {ξ : B.X} (hYinv : B.IsInvariant (componentIdeal {ξ}))
    (hYflow : ∀ (i : Fin B.chainLength), ∀ F ∈ maximalIdeal (B.X.presheaf.stalk ξ),
      CoeffsIn (maximalIdeal (B.X.presheaf.stalk ξ))
        (B.flow i (algebraMap _ B.X.functionField F))) :
    B.IsStable (componentIdeal {ξ} ⊔ B.boundary) := by
  have hpb : ∀ z, pullbackIdealAt (𝟙 B.X) (componentIdeal {ξ} ⊔ B.boundary) z =
      stalkIdeal (componentIdeal {ξ} ⊔ B.boundary) z := fun z => by
    rw [pullbackIdealAt, Scheme.Hom.stalkMap_id]
    erw [CommRingCat.hom_id, Ideal.map_id]
    rfl
  refine isStable_of_coeffsIn_lift B.isStable_top B.isNormalizedBlowup_id_top (RingHom.id _)
    (fun z => RingHom.ext fun f => by
      rw [RingHom.comp_apply, RingHom.comp_apply]
      erw [stalkMap_id_apply]
      rfl)
    B.flow (fun i q => by rw [PowerSeries.map_id]; rfl) (hYinv.sup B.isStable_boundary.1)
    (fun z hz => Scheme.IdealSheafData.support_antitone le_sup_right hz) fun i => ?_
  obtain ⟨N, hN⟩ := hint i
  refine ⟨N, hN, fun z hz g hg F hF => ?_⟩
  rw [hpb] at hF ⊢
  erw [stalkMap_id_apply]
  exact coeffsIn_rescale_componentIdeal_singleton_sup hYflow hN z hz hg hF

end Frame

section Local

variable {A : LinkFrame.{u} k} {J b I : A.X.IdealSheafData} {M : ℕ} {Y : Scheme.{u}}
  {g : Y ⟶ A.X} (hLR : A.IsStableLogResolution (J * (b ⊔ A.boundary ^ M)) I g)
  (hint : ∀ i, ∃ N, A.IsIntegralFlow i N) (hbinv : A.IsInvariant b) (hb0 : ∃ x, x ∉ b.support)
include hLR

/-- **The flows of `A_V` are integral.** A flow of `A` integral of level `N` lifts to a flow of the frame on `Y` integral of level `N` (`isIntegralFlow_blowupFrameOf`), which stays integral on `V` (`StableOpen.isIntegralFlow_restrictOpen`). -/
theorem IsStableLogResolution.isIntegralFlow_localFrame {i : Fin A.chainLength} {N : ℕ}
    (hN : A.IsIntegralFlow i N) : (hLR.localFrame hint hbinv hb0).IsIntegralFlow i N := by
  have := hLR.isIntegral
  exact (hLR.localOpen hint hbinv hb0).isIntegralFlow_restrictOpen
    (isIntegralFlow_blowupFrameOf hint hLR.isStable hLR.isNormalizedBlowup _ hN)

/-- **`V ⟶ X` is injective over the complement of the boundary**: the resolution is an isomorphism there, and `V` is open in `Y`. -/
theorem IsStableLogResolution.eq_of_localMap_eq (hJ : A.IsStable J)
    (hbM : A.IsStable (b ⊔ A.boundary ^ M)) {y₁ y₂ : (hLR.localFrame hint hbinv hb0).X}
    (hx : hLR.localMap hint hbinv hb0 y₁ ∉ A.boundary.support)
    (h : hLR.localMap hint hbinv hb0 y₁ = hLR.localMap hint hbinv hb0 y₂) : y₁ = y₂ := by
  have := hLR.isIso_restrict_boundary hJ hbM
  have key : ∀ z₁ z₂ : (hLR.localOpen hint hbinv hb0).U.toScheme,
      g ((hLR.localOpen hint hbinv hb0).U.ι z₁) ∉ A.boundary.support →
      g ((hLR.localOpen hint hbinv hb0).U.ι z₁) = g ((hLR.localOpen hint hbinv hb0).U.ι z₂) →
      z₁ = z₂ := fun z₁ z₂ hz e => by
    have hz₂ : g ((hLR.localOpen hint hbinv hb0).U.ι z₂) ∉ A.boundary.support := e ▸ hz
    have e' := (g ∣_ supportCompl A.boundary).isOpenEmbedding.injective
      (a₁ := ⟨(hLR.localOpen hint hbinv hb0).U.ι z₁, hz⟩)
      (a₂ := ⟨(hLR.localOpen hint hbinv hb0).U.ι z₂, hz₂⟩)
      (Subtype.ext ((morphismRestrict_base_coe g _ _).trans (e.trans
        (morphismRestrict_base_coe g (supportCompl A.boundary)
          ⟨(hLR.localOpen hint hbinv hb0).U.ι z₂, hz₂⟩).symm)))
    have e'' := congrArg Subtype.val e'
    exact (hLR.localOpen hint hbinv hb0).U.ι.isOpenEmbedding.injective e''
  exact key y₁ y₂ hx h

/-- **A point of `V` over the kernel point.** If `e^(-M) < |b|_m`, then the kernel point of `m` is off the support of `b`, and off the boundary, so it is the image of a point of `V` (`IsStableLogResolution.exists_localMap_eq`). -/
theorem IsStableLogResolution.exists_localMap_eq_kernelPoint (hJ : A.IsStable J)
    (hbM : A.IsStable (b ⊔ A.boundary ^ M)) {m : A.Link}
    (hM : Real.exp (-(M : ℝ)) < m.idealNorm b) :
    ∃ y, hLR.localMap hint hbinv hb0 y = m.kernelPoint :=
  hLR.exists_localMap_eq hint hbinv hb0 hJ hbM (kernelPoint_notMem_boundary m) fun h =>
    ((Real.exp_pos _).trans hM).ne' ((m.idealNorm_eq_zero_iff_kernelPoint_mem b).2 h)

variable (hJ : A.IsStable J) (hbM : A.IsStable (b ⊔ A.boundary ^ M)) {m : A.Link}
  {y : (hLR.localFrame hint hbinv hb0).X} (hy : hLR.localMap hint hbinv hb0 y = m.kernelPoint)
include hJ hbM hy

/-- **`I_{closure y} + π_V` is stable on `A_V`** (step L13c). Let `m` be maximal in its level fibre and `y` a point of `V` over its kernel point. The flows of `A_V` are integral (`IsStableLogResolution.isIntegralFlow_localFrame`), the ideal of the closure of `y` is invariant (`IsStableLogResolution.isInvariant_componentIdeal_localFrame`), and the flows of `A_V` keep the maximal ideal at `y` (`IsStableLogResolution.coeffsIn_maximalIdeal_flow_localFrame`). -/
theorem IsStableLogResolution.isStable_componentIdeal_sup_boundary_localFrame
    (hm : IsMaximalInFibre m) : (hLR.localFrame hint hbinv hb0).IsStable
      (componentIdeal {y} ⊔ (hLR.localFrame hint hbinv hb0).boundary) :=
  isStable_componentIdeal_singleton_sup_boundary (B := hLR.localFrame hint hbinv hb0)
    (fun i => (hint i).imp fun _ hN => hLR.isIntegralFlow_localFrame hint hbinv hb0 hN)
    (hLR.isInvariant_componentIdeal_localFrame hint hbinv hb0 hJ hbM hy hm)
    (fun i _ hF => hLR.coeffsIn_maximalIdeal_flow_localFrame hint hbinv hb0 hJ hbM hy hm i hF)

/-- **`|I_{closure y} + π_V| < 1` over `m`.** Let `u` be a point of the link of `A_V` over `m`. The map `V ⟶ X` sends the kernel point of `u` to that of `m` (`LiesOver.map_kernelPoint`), which is off the boundary, so the kernel point of `u` is `y` (`IsStableLogResolution.eq_of_localMap_eq`). It specializes to the centre of `u`, so the centre lies in the closure of `y` and `|I_{closure y}|_u < 1`. Also `|π_V|_u < 1`. -/
theorem IsStableLogResolution.idealNorm_componentIdeal_sup_lt_one
    (u : (hLR.localFrame hint hbinv hb0).Link)
    (hu : u.toBethPoint.LiesOver (hLR.localMap hint hbinv hb0) m.toBethPoint) :
    u.idealNorm (componentIdeal {y} ⊔ (hLR.localFrame hint hbinv hb0).boundary) < 1 := by
  have : LocallyOfFiniteType (hLR.localFrame hint hbinv hb0).toBase := IsVariety.finiteType
  have : IsLocallyNoetherian (hLR.localFrame hint hbinv hb0).X :=
    LocallyOfFiniteType.isLocallyNoetherian (hLR.localFrame hint hbinv hb0).toBase
  have hker : u.kernelPoint = y := hLR.eq_of_localMap_eq hint hbinv hb0 hJ hbM
    (by rw [hu.map_kernelPoint]; exact kernelPoint_notMem_boundary m)
    (hu.map_kernelPoint.trans hy.symm)
  rw [BethPoint.idealNorm_sup]
  refine max_lt ?_ u.idealNorm_boundary_lt_one
  rw [BethPoint.idealNorm_lt_one_iff, ← SetLike.mem_coe, coe_support_componentIdeal_singleton,
    ← specializes_iff_mem_closure, ← hker]
  exact u.toBethPoint.kernelPoint_specializes

end Local

section Maximal

variable {A : LinkFrame.{u} k} {J I : A.X.IdealSheafData} {M : ℕ} {Y : Scheme.{u}}
  {g : Y ⟶ A.X} {m : A.Link}
  (hLR : A.IsStableLogResolution (J * (A.closureBadIdeal m.kernelPoint ⊔ A.boundary ^ M)) I g)
  (hint : ∀ i, ∃ N, A.IsIntegralFlow i N)
  (hbinv : A.IsInvariant (A.closureBadIdeal m.kernelPoint))
  (hb0 : ∃ x, x ∉ (A.closureBadIdeal m.kernelPoint).support)
include hLR

/-- **Control near the level fibre of a maximal point** (step L13c). Let `m` be maximal in its level fibre, `b` the bad ideal of the closure of its kernel point, `e^(-M) < |b|_m`, and `g` a stable log resolution of `J (b + π^M)` along `I` with `J` stable. Let `y` be the point of `V` over the kernel point of `m`, and `σ` a stable ideal of `A_V` that is good at every point of the link of `A_V` where `|I_{closure y} + π_V| < 1`. Then a stable ideal of `A` controls `J` on an open neighbourhood of the level fibre of `m`. This is step L13b for `c = I_{closure y} + π_V`; the ideal `b + π^M` is stable (`IsMaximalInFibre.isStable_closureBadIdeal_sup_boundary_pow`). -/
theorem IsStableLogResolution.exists_controlsAt_nhds_levelFibre_of_isMaximalInFibre {p : ℕ}
    [Fact p.Prime] [CharP k p] (hk : IsFFiniteField k p) (hJ : A.IsStable J)
    (hm : IsMaximalInFibre m)
    (hM : Real.exp (-(M : ℝ)) < m.idealNorm (A.closureBadIdeal m.kernelPoint))
    {y : (hLR.localFrame hint hbinv hb0).X} (hy : hLR.localMap hint hbinv hb0 y = m.kernelPoint)
    {σ : (hLR.localOpen hint hbinv hb0).U.toScheme.IdealSheafData}
    (hσ : (hLR.localFrame hint hbinv hb0).IsStable σ)
    (hgood : ∀ u : (hLR.localFrame hint hbinv hb0).Link,
      u.idealNorm (componentIdeal {y} ⊔ (hLR.localFrame hint hbinv hb0).boundary) < 1 →
        IsGoodAt p (hLR.localFrame hint hbinv hb0).boundary σ u.toBethPoint) :
    ∃ I', A.IsStable I' ∧ ∃ N : Set A.Link, IsOpen N ∧ A.levelFibre m ⊆ N ∧
      ∀ w' ∈ N, ControlsAt p A.boundary I' J w'.toBethPoint := by
  have hbM := hm.isStable_closureBadIdeal_sup_boundary_pow hk hint M
  exact hLR.exists_controlsAt_nhds_levelFibre hint hbinv hb0 hJ hbM hM hσ
    (hLR.isStable_componentIdeal_sup_boundary_localFrame hint hbinv hb0 hJ hbM hy hm)
    (fun u hu => hLR.idealNorm_componentIdeal_sup_lt_one hint hbinv hb0 hJ hbM hy u hu) hgood

end Maximal

end LinkFrame

end Singularity
