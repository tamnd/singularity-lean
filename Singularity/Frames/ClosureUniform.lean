/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.ClosureUniformLift

/-!
# The uniform neighbourhood of a level fibre

For Statement P (node SG0V10110G), item P8 step L13b of the closure frames, on issue #1432. Let `g : Y ⟶ X` be a stable log resolution of `J (b + π^M)` along `I`, with `b + π^M` stable, let `V` be the open set of `Y` where `π^M 𝒪_Y ≤ b 𝒪_Y`, and let `A_V` be the restriction to `V` of the frame on `Y`. Let `m` be a point of the link of `A` with `e^(-M) < |b|_m`, and let `σ` and `c` be stable ideals of `A_V`. If `|c| < 1` at the points of the link of `A_V` over `m`, and `σ` is good at every point of the link of `A_V` where `|c| < 1`, then a stable ideal `I'` of `A` controls `J` on an open set of the link that contains the level fibre of `m`.

## The proof

Write `K_d(σ) = g_*((I 𝒪_Y)^d j_* σ̄)` for the composite ideal of the maximal extension of `σ`, and take `d` so large that `K_d(σ)` and `K_d(c)` are stable (step E2). The open set is `N = U₁ ∩ U₂` (`IsStableLogResolution.uniformNbhd`), where

* `U₁` is the set of `u'` with `e^(-M) < |b + π^M|_{u'}`, and
* `U₂` is the set of `u'` with `|K_d(c)|_{u'} < |I|_{u'}^d`.

Both are open, since norms of ideal sheaves are continuous on the link. Every point `u'` of `U₁` has a point `u` of the link of `A_V` over it (`IsStableLogResolution.exists_liesOver_localMap`). At such a pair `|K_d(c)|_{u'} = |I|_{u'}^d |c|_u` (step X0), and `|I|_{u'} > 0` since `I` is stable, so `u'` lies in `U₂` exactly when `|c|_u < 1` (`IsStableLogResolution.idealNorm_lt_one_iff_of_liesOver`).

The level fibre of `m` lies in `N`. The norms of the stable ideals `b + π^M`, `K_d(c)` and `I` are constant on it, and `m` lies in `N`: `|b + π^M|_m ≥ |b|_m > e^(-M)`, and `|c| < 1` at a point over `m`.

At a point `u'` of `N`, take `u` over `u'`. Then `|c|_u < 1`, so `σ` is good at `u`. The inverse image of `J` along `g` is invertible, so `K_d(σ)` controls `J` at `u'` (`controlsAt_of_isGoodAt_of_invertible`).

## Main results

* `LinkFrame.IsStableLogResolution.uniformNbhd`: the open set `U₁ ∩ U₂` of the link of `A`, with `isOpen_uniformNbhd` and `levelFibre_subset_uniformNbhd`.
* `LinkFrame.IsStableLogResolution.exists_controlsAt_nhds_levelFibre`: a stable ideal of `A` controls `J` on an open neighbourhood of the level fibre of `m`.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

namespace LinkFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k}
  {J b I : A.X.IdealSheafData} {M : ℕ} {Y : Scheme.{u}} {g : Y ⟶ A.X}
  (hLR : A.IsStableLogResolution (J * (b ⊔ A.boundary ^ M)) I g)
  (hint : ∀ i, ∃ N, A.IsIntegralFlow i N) (hbinv : A.IsInvariant b) (hb0 : ∃ x, x ∉ b.support)
include hLR

/-- **The uniform neighbourhood** `U₁ ∩ U₂` (step L13b): the points `u'` of the link of `A` with `e^(-M) < |b + π^M|_{u'}` and `|K_d(c)|_{u'} < |I|_{u'}^d`, where `K_d(c)` is the composite ideal of the maximal extension of `c` from `V`. -/
noncomputable def IsStableLogResolution.uniformNbhd
    (c : (hLR.localOpen hint hbinv hb0).U.toScheme.IdealSheafData) (d : ℕ) : Set A.Link :=
  {u' | Real.exp (-(M : ℝ)) < u'.idealNorm (b ⊔ A.boundary ^ M)} ∩
    {u' | u'.idealNorm (compositeIdeal g I ((hLR.localOpen hint hbinv hb0).maxExt c) d) <
      u'.idealNorm I ^ d}

/-- The uniform neighbourhood is open: norms of ideal sheaves are continuous on the link. -/
theorem IsStableLogResolution.isOpen_uniformNbhd
    (c : (hLR.localOpen hint hbinv hb0).U.toScheme.IdealSheafData) (d : ℕ) :
    IsOpen (hLR.uniformNbhd hint hbinv hb0 c d) :=
  (isOpen_lt continuous_const (LinkPoint.continuous_idealNorm _)).inter
    (isOpen_lt (LinkPoint.continuous_idealNorm _) ((LinkPoint.continuous_idealNorm _).pow d))

/-- **The second condition read on `A_V`** (step X0). Let `d` satisfy (P1) for `c`, and let `u` be a point of the link of `A_V` over `u'`. Then `|c|_u < 1` if and only if `|K_d(c)|_{u'} < |I|_{u'}^d`: the left side of the second condition is `|I|_{u'}^d |c|_u`, and `|I|_{u'} > 0`. -/
theorem IsStableLogResolution.idealNorm_lt_one_iff_of_liesOver
    {c : (hLR.localOpen hint hbinv hb0).U.toScheme.IdealSheafData} {d : ℕ}
    (hP : ∀ z, pullbackIdealAt g (compositeIdeal g I ((hLR.localOpen hint hbinv hb0).maxExt c) d) z =
      pullbackIdealAt g I z ^ d * stalkIdeal (Z := Y) ((hLR.localOpen hint hbinv hb0).maxExt c) z)
    (u : (hLR.localFrame hint hbinv hb0).Link) (u' : A.Link)
    (hu : u.toBethPoint.LiesOver (hLR.localMap hint hbinv hb0) u'.toBethPoint) :
    u.idealNorm c < 1 ↔
      u'.idealNorm (compositeIdeal g I ((hLR.localOpen hint hbinv hb0).maxExt c) d) <
        u'.idealNorm I ^ d := by
  have := hLR.isIntegral
  have e : u'.toBethPoint = (u.toBethPoint.comap (hLR.localOpen hint hbinv hb0).U.ι).comap g :=
    hu.eq_comap.trans (BethPoint.comap_comp _ g u.toBethPoint)
  have h := idealNorm_comap_compositeIdeal_maxExt hint hLR.isStable hLR.isNormalizedBlowup
    (hLR.localOpen hint hbinv hb0) hP u.toBethPoint
  have h' : u'.idealNorm (compositeIdeal g I ((hLR.localOpen hint hbinv hb0).maxExt c) d) =
      u'.idealNorm I ^ d * u.idealNorm c := by
    rw [e]; exact h
  rw [h', mul_lt_iff_lt_one_right (pow_pos (idealNorm_pos hLR.isStable u') d)]

/-- **The level fibre lies in the uniform neighbourhood.** Let `b + π^M` be stable, `e^(-M) < |b|_m`, `d` such that `K_d(c)` is stable and (P1) holds for `c`, and `|c| < 1` at every point of the link of `A_V` over `m`. Then the level fibre of `m` lies in `U₁ ∩ U₂`. -/
theorem IsStableLogResolution.levelFibre_subset_uniformNbhd (hJ : A.IsStable J)
    (hbM : A.IsStable (b ⊔ A.boundary ^ M)) {m : A.Link} (hM : Real.exp (-(M : ℝ)) < m.idealNorm b)
    {c : (hLR.localOpen hint hbinv hb0).U.toScheme.IdealSheafData} {d : ℕ}
    (hK : A.IsStable (compositeIdeal g I ((hLR.localOpen hint hbinv hb0).maxExt c) d))
    (hP : ∀ z, pullbackIdealAt g (compositeIdeal g I ((hLR.localOpen hint hbinv hb0).maxExt c) d) z =
      pullbackIdealAt g I z ^ d * stalkIdeal (Z := Y) ((hLR.localOpen hint hbinv hb0).maxExt c) z)
    (hcm : ∀ u : (hLR.localFrame hint hbinv hb0).Link,
      u.toBethPoint.LiesOver (hLR.localMap hint hbinv hb0) m.toBethPoint → u.idealNorm c < 1) :
    A.levelFibre m ⊆ hLR.uniformNbhd hint hbinv hb0 c d := by
  have h₁ : Real.exp (-(M : ℝ)) < m.idealNorm (b ⊔ A.boundary ^ M) := by
    rw [BethPoint.idealNorm_sup]
    exact hM.trans_le (le_max_left _ _)
  obtain ⟨u, hu⟩ := hLR.exists_liesOver_localMap hint hbinv hb0 hJ hbM m h₁
  have h₂ := (hLR.idealNorm_lt_one_iff_of_liesOver hint hbinv hb0 hP u m hu).1 (hcm u hu)
  intro w' hw'
  have hw : ∀ t, A.IsStable t → w'.idealNorm t = m.idealNorm t := hw'
  refine ⟨?_, ?_⟩
  · show Real.exp (-(M : ℝ)) < w'.idealNorm (b ⊔ A.boundary ^ M)
    rw [hw _ hbM]
    exact h₁
  · show w'.idealNorm (compositeIdeal g I ((hLR.localOpen hint hbinv hb0).maxExt c) d) <
      w'.idealNorm I ^ d
    rw [hw _ hK, hw _ hLR.isStable]
    exact h₂

/-- **Control on a neighbourhood of a level fibre** (step L13b). Let `g` be a stable log resolution of `J (b + π^M)` along `I`, with `J` and `b + π^M` stable, and let `e^(-M) < |b|_m`. Let `σ` and `c` be stable ideals of `A_V`, with `|c| < 1` at every point of the link of `A_V` over `m`, and let `σ` be good at every point of the link of `A_V` where `|c| < 1`. Then there are a stable ideal `I'` of `A` and an open set `N` of the link containing the level fibre of `m` such that `I'` controls `J` at every point of `N`. -/
theorem IsStableLogResolution.exists_controlsAt_nhds_levelFibre {p : ℕ} [Fact p.Prime]
    [CharP k p] (hJ : A.IsStable J) (hbM : A.IsStable (b ⊔ A.boundary ^ M)) {m : A.Link}
    (hM : Real.exp (-(M : ℝ)) < m.idealNorm b)
    {σ c : (hLR.localOpen hint hbinv hb0).U.toScheme.IdealSheafData}
    (hσ : (hLR.localFrame hint hbinv hb0).IsStable σ)
    (hc : (hLR.localFrame hint hbinv hb0).IsStable c)
    (hcm : ∀ u : (hLR.localFrame hint hbinv hb0).Link,
      u.toBethPoint.LiesOver (hLR.localMap hint hbinv hb0) m.toBethPoint → u.idealNorm c < 1)
    (hgood : ∀ u : (hLR.localFrame hint hbinv hb0).Link, u.idealNorm c < 1 →
      IsGoodAt p (hLR.localFrame hint hbinv hb0).boundary σ u.toBethPoint) :
    ∃ I', A.IsStable I' ∧ ∃ N : Set A.Link, IsOpen N ∧ A.levelFibre m ⊆ N ∧
      ∀ w' ∈ N, ControlsAt p A.boundary I' J w'.toBethPoint := by
  have := hLR.isIntegral
  obtain ⟨d₁, hd₁⟩ := exists_isStable_compositeIdeal_maxExt hint hLR.isStable
    hLR.isNormalizedBlowup (hLR.localOpen hint hbinv hb0) hσ
  obtain ⟨d₂, hd₂⟩ := exists_isStable_compositeIdeal_maxExt hint hLR.isStable
    hLR.isNormalizedBlowup (hLR.localOpen hint hbinv hb0) hc
  obtain ⟨hK, -, hP3⟩ := hd₁ (max d₁ d₂) (le_max_left _ _)
  obtain ⟨hKc, hPc, -⟩ := hd₂ (max d₁ d₂) (le_max_right _ _)
  refine ⟨_, hK, hLR.uniformNbhd hint hbinv hb0 c (max d₁ d₂),
    hLR.isOpen_uniformNbhd hint hbinv hb0 c _,
    hLR.levelFibre_subset_uniformNbhd hint hbinv hb0 hJ hbM hM hKc hPc hcm, fun w' hw' => ?_⟩
  obtain ⟨u, hu⟩ := hLR.exists_liesOver_localMap hint hbinv hb0 hJ hbM w' hw'.1
  exact controlsAt_of_isGoodAt_of_invertible hint hLR.isStable hLR.isNormalizedBlowup
    (hLR.localOpen hint hbinv hb0) hσ hK hP3 u w' hu hJ hLR.invertible_left
    (hgood u ((hLR.idealNorm_lt_one_iff_of_liesOver hint hbinv hb0 hPc u w' hu).2 hw'.2))

end LinkFrame

end Singularity
