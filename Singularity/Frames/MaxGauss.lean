/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.ChainGauss
import Singularity.Frames.CubeLink

/-!
# Maximal points of a level fibre

This file continues item PC.8 of the route change for Statement P (issue #1432): P8, charts near the level fibre, at every point of the link. The flows of the chain need not commute, so the Gauss point along one flow need not be fixed by the Gauss point along another one. This file uses a different point of the level fibre `Fib(w)`: one that is maximal for the order `m ≼ m'` meaning `|J|_m ≤ |J|_(m')` for every ideal sheaf `J`. Every Gauss point lies above its source for this order, so a maximal point is fixed by all of them at once.

## Existence

The order on `Fib(w)` is bounded on chains: for a chain `c`, the sets `Fib(w) ∩ {m | a ≼ m}` with `a ∈ c` are closed in the compact link and directed downward, so they have a common point. The empty chain is bounded by `w`. Zorn's lemma gives a maximal point.

## Fixed points

For every point `m` and every ideal sheaf `J`, `|J|_m ≤ |J|` at the Gauss point of `m` along a flow, since `|f|_m ≤ |f|_(m,i)` (constant coefficient), and also at the Gauss point along the torus, since `|f|_m ≤ max_ℓ |f_ℓ|_m`. These points lie in `Fib(m)`, so at a maximal `m` all norms of ideal sheaves agree, and the points are equal to `m` (Theorem 7.3.7, `LinkPoint.eq_of_idealNorm_eq`).

So at a maximal `m` the seminorm of `m` is its own Gauss seminorm along each flow: `|g|_m = sup_k |θ_(i,k)(g)|_m Λ_i^k` on the whole local ring at the centre. Two multiplicative seminorms on a local ring of a scheme that agree on the sections over an affine open set are equal, since the local ring is a localization of the sections. In particular `|θ_(i,k)(g)|_m Λ_i^k ≤ |g|_m`, and the support of `m` is invariant under every flow. Along the torus, `|f_ℓ|_m ≤ |f|_m` for the homogeneous components `f_ℓ` of a section `f` over `U_x`.

## Main definitions

* `LinkFrame.IdealNormLE m m'`: `|J|_m ≤ |J|_(m')` for every ideal sheaf `J`.
* `LinkFrame.IsMaximalInFibre m`: `m` is maximal in its level fibre for this order.

## Main results

* `stalkSeminorm_eq_of_germ`: multiplicative seminorms on a local ring that agree on the sections over an affine open set are equal.
* `LinkFrame.exists_isMaximalInFibre`: every level fibre contains a maximal point.
* `LinkFrame.IsMaximalInFibre.flowGaussLink_eq`, `LinkFrame.IsMaximalInFibre.torusLink_eq`: a maximal point is fixed by every Gauss point.
* `LinkFrame.IsMaximalInFibre.seminorm_eq_flowGaussValue`, `LinkFrame.IsMaximalInFibre.ratSeminorm_flowRatCoeff_eq_zero`, `LinkFrame.IsMaximalInFibre.seminorm_germ_decompose_le`: the seminorm at a maximal point, and the invariance of its support.
* `LinkFrame.FrameSystem.chartsNearFibreAt_of_isMaximalInFibre`: P8 at every point of `L_∅` from (R1) at every maximal point.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry

universe u

namespace Singularity

/-- Two multiplicative seminorms on the local ring at `x` that agree on the sections over an affine open set `U ∋ x` are equal: every germ is `s / t` with `s, t` sections and `t` a unit at `x`. -/
theorem stalkSeminorm_eq_of_germ {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U) {x : X}
    (hx : x ∈ U) {v v' : MulRingSeminorm (X.presheaf.stalk x)}
    (h : ∀ f : Γ(X, U), v (X.presheaf.germ U x hx f) = v' (X.presheaf.germ U x hx f)) : v = v' := by
  let := TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨x, hx⟩
  have := hU.isLocalization_stalk ⟨x, hx⟩
  ext g
  obtain ⟨⟨s, t⟩, hst⟩ := IsLocalization.surj (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl g
  have key : ∀ w : MulRingSeminorm (X.presheaf.stalk x),
      w g = w (X.presheaf.germ U x hx s) / w (X.presheaf.germ U x hx t) := by
    intro w
    have hne : w (X.presheaf.germ U x hx t) ≠ 0 := by
      obtain ⟨u, hu⟩ := IsLocalization.map_units (X.presheaf.stalk x) t
      intro h0
      have h1 := map_mul w (u : X.presheaf.stalk x) ↑u⁻¹
      rw [Units.mul_inv, map_one, hu] at h1
      rw [show w (algebraMap Γ(X, U) (X.presheaf.stalk x) t) = 0 from h0, zero_mul] at h1
      exact one_ne_zero h1
    rw [eq_div_iff hne, ← map_mul]
    exact congrArg w hst
  rw [key v, key v', h, h]

/-- Equal points of `X^beth` have equal seminorms on germs. -/
theorem BethPoint.seminorm_germ_congr {X : Scheme.{u}} {w w' : BethPoint X} (h : w = w')
    {U : X.Opens} (hw : w.centre ∈ U) (hw' : w'.centre ∈ U) (f : Γ(X, U)) :
    w.seminorm (X.presheaf.germ U _ hw f) = w'.seminorm (X.presheaf.germ U _ hw' f) := by
  subst h
  rfl

namespace LinkFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k}

/-- `|J|_w` is the supremum of `|f|_w` over the sections `f` of `J` on `U_x`, `x` the centre of `w`. -/
theorem idealNorm_eq_seminormIdeal (w : BethPoint A.X) (J : A.X.IdealSheafData) :
    w.idealNorm J =
      seminormIdeal (A.sectionSeminorm w) (J.ideal (A.stableOpen w.centre)) := by
  simp only [BethPoint.idealNorm, BethPoint.norm]
  rw [stalkIdeal_eq_map_germ J (A.stableOpen w.centre) (A.mem_stableOpen w.centre)]
  exact seminormIdeal_map_eq w.le_one (fun _ => rfl) _

/-- The norm of `J` at the point defined by a seminorm `v` on the sections over `U_x`. -/
theorem idealNorm_ofSeminorm_stableOpen (w : BethPoint A.X)
    (v : MulRingSeminorm Γ(A.X, A.stableOpen w.centre)) (hv : ∀ f, v f ≤ 1)
    (J : A.X.IdealSheafData) :
    (BethPoint.ofSeminorm (A.stableOpen w.centre).2 v hv).idealNorm J =
      seminormIdeal v (J.ideal (A.stableOpen w.centre)) := by
  have hc := BethPoint.ofSeminorm_centre_mem (A.stableOpen w.centre).2 v hv
  simp only [BethPoint.idealNorm, BethPoint.norm]
  rw [stalkIdeal_eq_map_germ J (A.stableOpen w.centre) hc]
  exact seminormIdeal_map_eq (BethPoint.ofSeminorm (A.stableOpen w.centre).2 v hv).le_one
    (BethPoint.ofSeminorm_germ (A.stableOpen w.centre).2 v hv hc) _

/-- `|J|_w ≤ |J|` at the point defined by a seminorm `v ≥ |·|_w` on the sections over `U_x`. -/
theorem idealNorm_le_ofSeminorm_stableOpen (w : BethPoint A.X)
    {v : MulRingSeminorm Γ(A.X, A.stableOpen w.centre)} (hv : ∀ f, v f ≤ 1)
    (h : ∀ f, A.sectionSeminorm w f ≤ v f) (J : A.X.IdealSheafData) :
    w.idealNorm J ≤ (BethPoint.ofSeminorm (A.stableOpen w.centre).2 v hv).idealNorm J := by
  rw [idealNorm_eq_seminormIdeal, idealNorm_ofSeminorm_stableOpen]
  exact seminormIdeal_le fun f hf => (h f).trans (le_seminormIdeal hv hf)

/-- If the point defined by a seminorm `v` on the sections over `U_x` is `w`, then `v` is the seminorm of `w` on these sections. -/
theorem seminorm_germ_of_ofSeminorm_eq {w : BethPoint A.X}
    {v : MulRingSeminorm Γ(A.X, A.stableOpen w.centre)} {hv : ∀ f, v f ≤ 1}
    (h : BethPoint.ofSeminorm (A.stableOpen w.centre).2 v hv = w)
    (f : Γ(A.X, A.stableOpen w.centre)) :
    w.seminorm (A.X.presheaf.germ _ w.centre (A.mem_stableOpen w.centre) f) = v f := by
  rw [← BethPoint.ofSeminorm_germ (A.stableOpen w.centre).2 v hv
    (BethPoint.ofSeminorm_centre_mem _ v hv) f]
  exact BethPoint.seminorm_germ_congr h.symm _ _ f

/-- The order `m ≼ m'` on the link: `|J|_m ≤ |J|_(m')` for every ideal sheaf `J`. -/
def IdealNormLE (m m' : A.Link) : Prop :=
  ∀ J : A.X.IdealSheafData, m.idealNorm J ≤ m'.idealNorm J

/-- `m` is maximal in its level fibre for the order `≼`. -/
def IsMaximalInFibre (m : A.Link) : Prop :=
  ∀ m' ∈ A.levelFibre m, IdealNormLE m m' → IdealNormLE m' m

theorem isClosed_setOf_idealNormLE (m : A.Link) : IsClosed {m' : A.Link | IdealNormLE m m'} := by
  simp only [IdealNormLE, Set.ofPred_forall]
  exact isClosed_iInter fun J => isClosed_le continuous_const (LinkPoint.continuous_idealNorm J)

/-- Every level fibre contains a maximal point, by Zorn's lemma and compactness of the link. -/
theorem exists_isMaximalInFibre (w : A.Link) : ∃ m ∈ A.levelFibre w, IsMaximalInFibre m := by
  have hb : ∀ c : Set (A.levelFibre w), IsChain (fun a b => IdealNormLE a.1 b.1) c →
      ∃ ub : A.levelFibre w, ∀ a ∈ c, IdealNormLE a.1 ub.1 := by
    intro c hc
    rcases c.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
    · exact ⟨⟨w, mem_levelFibre_self w⟩, fun a ha => ha.elim⟩
    have : Nonempty c := ⟨⟨a₀, ha₀⟩⟩
    let t : c → Set A.Link := fun a => A.levelFibre w ∩ {m | IdealNormLE a.1.1 m}
    have hcl : ∀ a, IsClosed (t a) := fun a =>
      (isClosed_levelFibre w).inter (isClosed_setOf_idealNormLE a.1.1)
    have hd : Directed (· ⊇ ·) t := by
      intro a b
      rcases eq_or_ne a b with rfl | hab
      · exact ⟨a, Set.Subset.rfl, Set.Subset.rfl⟩
      rcases hc a.2 b.2 (fun h => hab (Subtype.ext h)) with h | h
      · exact ⟨b, fun x hx => ⟨hx.1, fun J => (h J).trans (hx.2 J)⟩, Set.Subset.rfl⟩
      · exact ⟨a, Set.Subset.rfl, fun x hx => ⟨hx.1, fun J => (h J).trans (hx.2 J)⟩⟩
    obtain ⟨m, hm⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t hd
      (fun a => ⟨a.1.1, a.1.2, fun J => le_rfl⟩) (fun a => (hcl a).isCompact) hcl
    rw [Set.mem_iInter] at hm
    exact ⟨⟨m, (hm ⟨a₀, ha₀⟩).1⟩, fun a ha => (hm ⟨a, ha⟩).2⟩
  obtain ⟨m, hm⟩ := exists_maximal_of_chains_bounded hb fun hab hbc J => (hab J).trans (hbc J)
  exact ⟨m.1, m.2, fun m' hm' h => hm ⟨m', mem_levelFibre_trans m.2 hm'⟩ h⟩

/-- `|J|_m ≤ |J|_(m,i)` for every ideal sheaf `J`. -/
theorem idealNormLE_flowGaussLink (m : A.Link) (i : Fin A.chainLength) :
    IdealNormLE m (flowGaussLink m i) :=
  idealNorm_le_ofSeminorm_stableOpen m.toBethPoint (flowSeminorm_le_one m i)
    (sectionSeminorm_le_flowSeminorm m i)

/-- `|J|_m ≤ |J|_(m^T)` for every ideal sheaf `J`. -/
theorem idealNormLE_torusLink (m : A.Link) : IdealNormLE m (torusLink m) :=
  idealNorm_le_ofSeminorm_stableOpen m.toBethPoint (torusSeminorm_le_one m.toBethPoint)
    (le_gradedValue_self (sectionSeminorm_le_one m.toBethPoint))

namespace IsMaximalInFibre

variable {m : A.Link} (hm : IsMaximalInFibre m)
include hm

theorem eq_of_mem_levelFibre {m' : A.Link} (h₁ : m' ∈ A.levelFibre m) (h₂ : IdealNormLE m m') :
    m' = m :=
  LinkPoint.eq_of_idealNorm_eq fun J _ => le_antisymm (hm m' h₁ h₂ J) (h₂ J)

/-- A maximal point is its own Gauss point along every flow. -/
theorem flowGaussLink_eq (i : Fin A.chainLength) : flowGaussLink m i = m :=
  hm.eq_of_mem_levelFibre (flowGaussLink_mem_levelFibre m i) (idealNormLE_flowGaussLink m i)

/-- A maximal point is its own Gauss point along the torus. -/
theorem torusLink_eq : torusLink m = m :=
  hm.eq_of_mem_levelFibre (torusLink_mem_levelFibre m) (idealNormLE_torusLink m)

/-- At a maximal point, `|g|_m = sup_k |θ_(i,k)(g)|_m Λ_i^k` for every germ `g` at the centre. -/
theorem seminorm_eq_flowGaussValue (i : Fin A.chainLength) (g : A.X.presheaf.stalk m.centre) :
    m.seminorm g = flowGaussValue m i g := by
  have e : m.seminorm = flowStalkSeminorm m i :=
    stalkSeminorm_eq_of_germ (A.stableOpen m.centre).2 (A.mem_stableOpen m.centre) fun f =>
      seminorm_germ_of_ofSeminorm_eq (congrArg LinkPoint.toBethPoint (hm.flowGaussLink_eq i)) f
  rw [e, flowStalkSeminorm_apply]

/-- At a maximal point, `|θ_(i,k)(g)|_m Λ_i^k ≤ |g|_m`. -/
theorem ratSeminorm_flowRatCoeff_mul_le (i : Fin A.chainLength) (g : A.X.presheaf.stalk m.centre)
    (n : ℕ) : m.toBethPoint.ratSeminorm (flowRatCoeff m i g n) * A.radius i ^ n ≤ m.seminorm g :=
  (le_flowGaussValue m i g n).trans_eq (hm.seminorm_eq_flowGaussValue i g).symm

/-- The support of a maximal point is invariant under every flow: `|g|_m = 0` gives `|θ_(i,k)(g)|_m = 0`. -/
theorem ratSeminorm_flowRatCoeff_eq_zero (i : Fin A.chainLength)
    {g : A.X.presheaf.stalk m.centre} (hg : m.seminorm g = 0) (n : ℕ) :
    m.toBethPoint.ratSeminorm (flowRatCoeff m i g n) = 0 := by
  have h := hm.ratSeminorm_flowRatCoeff_mul_le i g n
  rw [hg] at h
  exact le_antisymm
    (le_of_mul_le_mul_right (by rwa [zero_mul]) (pow_pos (A.radius_pos i) n)) (apply_nonneg _ _)

/-- At a maximal point, `|f_ℓ|_m ≤ |f|_m` for the homogeneous components of a section over `U_x`. -/
theorem seminorm_germ_decompose_le (f : Γ(A.X, A.stableOpen m.centre)) (ℓ : Fin A.rank → ℤ) :
    m.seminorm (A.X.presheaf.germ _ m.centre (A.mem_stableOpen m.centre)
      (DirectSum.decompose (A.sectionWeight m.centre) f ℓ)) ≤
      m.seminorm (A.X.presheaf.germ _ m.centre (A.mem_stableOpen m.centre) f) := by
  rw [seminorm_germ_of_ofSeminorm_eq (congrArg LinkPoint.toBethPoint hm.torusLink_eq) f,
    torusSeminorm_apply]
  exact le_gradedValue (sectionSeminorm_le_one m.toBethPoint) f ℓ

/-- The support of a maximal point is invariant under the torus. -/
theorem seminorm_germ_decompose_eq_zero {f : Γ(A.X, A.stableOpen m.centre)}
    (hf : m.seminorm (A.X.presheaf.germ _ m.centre (A.mem_stableOpen m.centre) f) = 0)
    (ℓ : Fin A.rank → ℤ) :
    m.seminorm (A.X.presheaf.germ _ m.centre (A.mem_stableOpen m.centre)
      (DirectSum.decompose (A.sectionWeight m.centre) f ℓ)) = 0 :=
  le_antisymm (hf ▸ hm.seminorm_germ_decompose_le f ℓ) (apply_nonneg _ _)

end IsMaximalInFibre

/-- Proposition 11.4.1, P8 at every point of `L_∅`, from clause (R1) at every maximal point of a level fibre. -/
theorem FrameSystem.chartsNearFibreAt_of_isMaximalInFibre {p : ℕ} (G : A.FrameSystem p)
    (h : ∀ m : A.Link, IsMaximalInFibre m → A.ChartNearFibreAt p m) (z : G.sys.L ∅) :
    G.sys.ChartsNearFibreAt z := by
  obtain ⟨m, hmw, hm⟩ := exists_isMaximalInFibre (G.link z)
  exact G.chartsNearFibreAt ((chartNearFibreAt_iff_of_mem_levelFibre hmw).2 (h m hm))

end LinkFrame

end Singularity
