/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.ClosureUniformStrict
import Singularity.Frames.ClosureUniformThreshold

/-!
# The uniform neighbourhood at a maximal point, with a threshold

For Statement P (node SG0V10110G), item P8 step T2 of the closure frames, on issue #1432. Step L13c asks for a stable ideal `σ` of `A_V` that is good wherever `|I_{closure y} + π_V| < 1`, that is, at every point of the link of `A_V` centred on the closure of `y` in `V`. Here we ask for less: goodness only where `|I_{closure y} + π_V^(L+1)| < e^(-L)` for some `L`. On the link `|π_V| = e^(-1)`, so this is the set where `|I_{closure y}| < e^(-L)`, and for `L` large its points are centred on the strict transform of the closure of `y`.

## The proof

The ideal `c = I_{closure y} + π_V^(L+1)` is stable on `A_V` by the argument of step L13c for `I_{closure y} + π_V`: the rescaled flows keep the stalk of `I_{closure y}`, and they keep `(g)`, hence `(g)^(L+1)`. Let `u` be a point of the link of `A_V` over `m`. Its kernel point is `y`, so `|I_{closure y}|_u = 0` and `|c|_u = e^(-(L+1)) < e^(-L)`. Step L13b with the threshold `θ = e^(-L)` (step T1) gives the control.

## Main results

* `LinkFrame.isStable_componentIdeal_singleton_sup_boundary_pow`: on any frame, `I_{closure ξ} + π^n` is stable when the closure of `ξ` is invariant and the flows keep the maximal ideal at `ξ`.
* `LinkFrame.IsStableLogResolution.idealNorm_componentIdeal_sup_pow_of_liesOver`: `|I_{closure y} + π_V^n|_u = e^(-n)` at every point `u` over `m`.
* `LinkFrame.IsStableLogResolution.exists_controlsAt_nhds_levelFibre_of_isMaximalInFibre_of_lt`: step L13c with the threshold `e^(-L)`.
-/

open AlgebraicGeometry CategoryTheory IsLocalRing PowerSeries

universe u

namespace Singularity

namespace LinkFrame

variable {k : Type u} [Field k]

section Frame

variable {B : LinkFrame.{u} k}

/-- The rescaled flows keep the stalks of `I_{closure ξ} + π^n`. Let `θ_i` be integral of level `N` and read at `x`, with `π_x = (g)`, so that the stalk is `I_{closure ξ, x} + (g)^n`. The rescaled flow keeps `𝒪_{X,x}`, sends `g` into `(g)`, since the boundary is stable and `𝒪_{X,x}` is normal, and so keeps `(g)^n`. It keeps the stalk of `I_{closure ξ}` (`coeffsIn_rescale_componentIdeal_singleton`). -/
theorem coeffsIn_rescale_componentIdeal_singleton_sup_pow {ξ : B.X}
    (hYflow : ∀ (i : Fin B.chainLength), ∀ F ∈ maximalIdeal (B.X.presheaf.stalk ξ),
      CoeffsIn (maximalIdeal (B.X.presheaf.stalk ξ)) (B.flow i (algebraMap _ B.X.functionField F)))
    {i : Fin B.chainLength} {N : ℕ} (hN : B.IsIntegralFlow i N) (x : B.X) (hx : x ∈ B.Dom i)
    {g : B.X.presheaf.stalk x} (hg : stalkIdeal B.boundary x = Ideal.span {g}) (n : ℕ)
    {F : B.X.presheaf.stalk x} (hF : F ∈ stalkIdeal (componentIdeal {ξ} ⊔ B.boundary ^ n) x) :
    CoeffsIn (stalkIdeal (componentIdeal {ξ} ⊔ B.boundary ^ n) x)
      (rescale (algebraMap _ B.X.functionField g ^ N) (B.flow i (algebraMap _ _ F))) := by
  set Θ := (rescale (algebraMap (B.X.presheaf.stalk x) B.X.functionField g ^ N)).comp
    (B.flow i)
  have hcoeff : ∀ q t, coeff t (Θ q) = algebraMap _ _ g ^ (N * t) * coeff t (B.flow i q) :=
    fun q t => by rw [RingHom.comp_apply, coeff_rescale, ← pow_mul]
  have htop : ∀ r, CoeffsIn (⊤ : Ideal (B.X.presheaf.stalk x)) (Θ (algebraMap _ _ r)) :=
    fun r t => by
      obtain ⟨z, hz⟩ := hN.2 x (mem_dom_iff.1 hx) g hg r t
      exact ⟨z, Submodule.mem_top, by rw [hcoeff, hz]⟩
  have hgg : CoeffsIn (Ideal.span {g}) (Θ (algebraMap _ _ g)) := by
    intro t
    rcases t.eq_zero_or_pos with rfl | ht
    · exact ⟨g, Ideal.mem_span_singleton_self g, by
        rw [hcoeff, Nat.mul_zero, pow_zero, one_mul, coeff_zero_eq_constantCoeff_apply,
          B.constantCoeff_flow]⟩
    have := B.isIntegrallyClosed x
    obtain ⟨z, hz, hzi⟩ := hN.exists_isIntegralOverIdeal_coeff B.isStable_boundary hx hg
      (hg ▸ Ideal.mem_span_singleton_self g) ht
    have hmem := Algebra.isIntegralOverIdeal_iff_mem_integralClosurePow.1 hzi
    rw [hg, Algebra.integralClosurePow_span_singleton (ne_zero_of_stalkIdeal_boundary_eq hg),
      pow_one] at hmem
    exact ⟨z, hmem, by rw [hcoeff, hz]⟩
  have hπ : ∀ a ∈ Ideal.span {g}, CoeffsIn (Ideal.span {g}) (Θ (algebraMap _ _ a)) :=
    fun a ha => coeffsIn_span_of_forall Θ htop (fun μ hμ => by
      rw [Set.mem_singleton_iff.1 hμ]
      exact hgg) ha
  change CoeffsIn _ (Θ (algebraMap _ _ F))
  rw [stalkIdeal_sup, stalkIdeal_pow, hg] at hF ⊢
  obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.1 hF
  rw [map_add, map_add]
  refine (CoeffsIn.mono le_sup_left ?_).add (CoeffsIn.mono le_sup_right ?_)
  · exact coeffsIn_rescale_componentIdeal_singleton hYflow hN x hx hg ha
  · exact coeffsIn_pow_of_forall Θ htop hπ n hc

/-- **The ideal `I_{closure ξ} + π^n` is stable.** Let every flow be integral, the ideal of the closure of `ξ` invariant and the maximal ideal of the local ring at `ξ` kept by the flows. The ideal is invariant, its support lies in the boundary, and the rescaled flows keep its stalks (`coeffsIn_rescale_componentIdeal_singleton_sup_pow`), so `isStable_of_coeffsIn_lift` applies to the identity of `X`. -/
theorem isStable_componentIdeal_singleton_sup_boundary_pow
    (hint : ∀ i, ∃ N, B.IsIntegralFlow i N) {ξ : B.X}
    (hYinv : B.IsInvariant (componentIdeal {ξ}))
    (hYflow : ∀ (i : Fin B.chainLength), ∀ F ∈ maximalIdeal (B.X.presheaf.stalk ξ),
      CoeffsIn (maximalIdeal (B.X.presheaf.stalk ξ))
        (B.flow i (algebraMap _ B.X.functionField F))) (n : ℕ) :
    B.IsStable (componentIdeal {ξ} ⊔ B.boundary ^ n) := by
  have hpb : ∀ z, pullbackIdealAt (𝟙 B.X) (componentIdeal {ξ} ⊔ B.boundary ^ n) z =
      stalkIdeal (componentIdeal {ξ} ⊔ B.boundary ^ n) z := fun z => by
    rw [pullbackIdealAt, Scheme.Hom.stalkMap_id]
    erw [CommRingCat.hom_id, Ideal.map_id]
    rfl
  refine isStable_of_coeffsIn_lift B.isStable_top B.isNormalizedBlowup_id_top (RingHom.id _)
    (fun z => RingHom.ext fun f => by
      rw [RingHom.comp_apply, RingHom.comp_apply]
      erw [stalkMap_id_apply]
      rfl)
    B.flow (fun i q => by rw [PowerSeries.map_id]; rfl)
    (hYinv.sup (B.isStable_boundary.pow n).1)
    (fun z hz => support_pow_subset _ n (Scheme.IdealSheafData.support_antitone le_sup_right hz))
    fun i => ?_
  obtain ⟨N, hN⟩ := hint i
  refine ⟨N, hN, fun z hz g hg F hF => ?_⟩
  rw [hpb] at hF ⊢
  erw [stalkMap_id_apply]
  exact coeffsIn_rescale_componentIdeal_singleton_sup_pow hYflow hN z hz hg n hF

end Frame

section Local

variable {A : LinkFrame.{u} k} {J b I : A.X.IdealSheafData} {M : ℕ} {Y : Scheme.{u}}
  {g : Y ⟶ A.X} (hLR : A.IsStableLogResolution (J * (b ⊔ A.boundary ^ M)) I g)
  (hint : ∀ i, ∃ N, A.IsIntegralFlow i N) (hbinv : A.IsInvariant b) (hb0 : ∃ x, x ∉ b.support)
  (hJ : A.IsStable J) (hbM : A.IsStable (b ⊔ A.boundary ^ M)) {m : A.Link}
  {y : (hLR.localFrame hint hbinv hb0).X} (hy : hLR.localMap hint hbinv hb0 y = m.kernelPoint)
include hLR hJ hbM hy

/-- **`I_{closure y} + π_V^n` is stable on `A_V`.** As for `I_{closure y} + π_V` (`IsStableLogResolution.isStable_componentIdeal_sup_boundary_localFrame`). -/
theorem IsStableLogResolution.isStable_componentIdeal_sup_boundary_pow_localFrame
    (hm : IsMaximalInFibre m) (n : ℕ) : (hLR.localFrame hint hbinv hb0).IsStable
      (componentIdeal {y} ⊔ (hLR.localFrame hint hbinv hb0).boundary ^ n) :=
  isStable_componentIdeal_singleton_sup_boundary_pow (B := hLR.localFrame hint hbinv hb0)
    (fun i => (hint i).imp fun _ hN => hLR.isIntegralFlow_localFrame hint hbinv hb0 hN)
    (hLR.isInvariant_componentIdeal_localFrame hint hbinv hb0 hJ hbM hy hm)
    (fun i _ hF => hLR.coeffsIn_maximalIdeal_flow_localFrame hint hbinv hb0 hJ hbM hy hm i hF) n

/-- **`|I_{closure y} + π_V^n| = e^(-n)` over `m`.** Let `u` be a point of the link of `A_V` over `m`. Its kernel point is `y` (`IsStableLogResolution.eq_of_localMap_eq`), which lies in the closure of `y`, so `|I_{closure y}|_u = 0`. Also `|π_V|_u = e^(-1)`, since `u` is on the link. -/
theorem IsStableLogResolution.idealNorm_componentIdeal_sup_pow_of_liesOver
    (u : (hLR.localFrame hint hbinv hb0).Link)
    (hu : u.toBethPoint.LiesOver (hLR.localMap hint hbinv hb0) m.toBethPoint) (n : ℕ) :
    u.idealNorm (componentIdeal {y} ⊔ (hLR.localFrame hint hbinv hb0).boundary ^ n) =
      Real.exp (-(n : ℝ)) := by
  have hker : u.kernelPoint = y := hLR.eq_of_localMap_eq hint hbinv hb0 hJ hbM
    (by rw [hu.map_kernelPoint]; exact kernelPoint_notMem_boundary m)
    (hu.map_kernelPoint.trans hy.symm)
  have h0 : u.idealNorm (componentIdeal {y}) = 0 := by
    rw [u.idealNorm_eq_zero_iff_kernelPoint_mem, ← SetLike.mem_coe,
      coe_support_componentIdeal_singleton, hker]
    exact subset_closure (Set.mem_singleton y)
  rw [BethPoint.idealNorm_sup, BethPoint.idealNorm_pow, h0, u.idealNorm_boundary,
    ← Real.exp_nat_mul, mul_neg_one]
  exact max_eq_right (Real.exp_pos _).le

end Local

section Maximal

variable {A : LinkFrame.{u} k} {J I : A.X.IdealSheafData} {M : ℕ} {Y : Scheme.{u}}
  {g : Y ⟶ A.X} {m : A.Link}
  (hLR : A.IsStableLogResolution (J * (A.closureBadIdeal m.kernelPoint ⊔ A.boundary ^ M)) I g)
  (hint : ∀ i, ∃ N, A.IsIntegralFlow i N)
  (hbinv : A.IsInvariant (A.closureBadIdeal m.kernelPoint))
  (hb0 : ∃ x, x ∉ (A.closureBadIdeal m.kernelPoint).support)
include hLR

/-- **Control near the level fibre of a maximal point, with a threshold** (step T2). Let `m` be maximal in its level fibre, `b` the bad ideal of the closure of its kernel point, `e^(-M) < |b|_m`, and `g` a stable log resolution of `J (b + π^M)` along `I` with `J` stable. Let `y` be the point of `V` over the kernel point of `m`, and `σ` a stable ideal of `A_V` such that for some `L`, `σ` is good at every point of the link of `A_V` where `|I_{closure y} + π_V^(L+1)| < e^(-L)`. Then a stable ideal of `A` controls `J` on an open neighbourhood of the level fibre of `m`. This is step T1 for `c = I_{closure y} + π_V^(L+1)` and `θ = e^(-L)`. -/
theorem IsStableLogResolution.exists_controlsAt_nhds_levelFibre_of_isMaximalInFibre_of_lt
    {p : ℕ} [Fact p.Prime] [CharP k p] (hk : IsFFiniteField k p) (hJ : A.IsStable J)
    (hm : IsMaximalInFibre m)
    (hM : Real.exp (-(M : ℝ)) < m.idealNorm (A.closureBadIdeal m.kernelPoint))
    {y : (hLR.localFrame hint hbinv hb0).X} (hy : hLR.localMap hint hbinv hb0 y = m.kernelPoint)
    {σ : (hLR.localOpen hint hbinv hb0).U.toScheme.IdealSheafData}
    (hσ : (hLR.localFrame hint hbinv hb0).IsStable σ)
    (hgood : ∃ L : ℕ, ∀ u : (hLR.localFrame hint hbinv hb0).Link,
      u.idealNorm (componentIdeal {y} ⊔ (hLR.localFrame hint hbinv hb0).boundary ^ (L + 1)) <
        Real.exp (-(L : ℝ)) →
      IsGoodAt p (hLR.localFrame hint hbinv hb0).boundary σ u.toBethPoint) :
    ∃ I', A.IsStable I' ∧ ∃ N : Set A.Link, IsOpen N ∧ A.levelFibre m ⊆ N ∧
      ∀ w' ∈ N, ControlsAt p A.boundary I' J w'.toBethPoint := by
  have hbM := hm.isStable_closureBadIdeal_sup_boundary_pow hk hint M
  obtain ⟨L, hL⟩ := hgood
  refine hLR.exists_controlsAt_nhds_levelFibre_of_lt hint hbinv hb0 hJ hbM hM hσ
    (hLR.isStable_componentIdeal_sup_boundary_pow_localFrame hint hbinv hb0 hJ hbM hy hm (L + 1))
    (fun u hu => ?_) hL
  rw [hLR.idealNorm_componentIdeal_sup_pow_of_liesOver hint hbinv hb0 hJ hbM hy u hu]
  exact Real.exp_lt_exp.2 (by push_cast; linarith)

end Maximal

end LinkFrame

end Singularity
