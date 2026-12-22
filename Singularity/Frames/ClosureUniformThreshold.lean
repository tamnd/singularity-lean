/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.ClosureUniform

/-!
# The uniform neighbourhood of a level fibre, with a threshold

For Statement P (node SG0V10110G), item P8 step T1 of the closure frames, on issue #1432. Step L13b gives control on a neighbourhood of the level fibre of `m` from stable ideals `σ` and `c` of `A_V`, when `|c| < 1` over `m` and `σ` is good wherever `|c| < 1`. Here the bound `1` becomes any real number `θ`: if `|c| < θ` at the points over `m`, and `σ` is good wherever `|c| < θ`, then a stable ideal of `A` controls `J` on an open neighbourhood of the level fibre of `m`.

## The proof

The proof of step L13b goes through with `θ` in place of `1`. The open set is `U₁ ∩ U₂(θ)`, where `U₂(θ)` is the set of `u'` with `|K_d(c)|_{u'} < θ |I|_{u'}^d`. At a pair `u` over `u'` the norm `|K_d(c)|_{u'}` is `|I|_{u'}^d |c|_u` (step X0), and `|I|_{u'} > 0`, so `u'` lies in `U₂(θ)` exactly when `|c|_u < θ`. The norms of stable ideals are constant on a level fibre, and so is `θ`.

## Main results

* `LinkFrame.IsStableLogResolution.uniformNbhdLt`: the open set `U₁ ∩ U₂(θ)`, with `isOpen_uniformNbhdLt` and `levelFibre_subset_uniformNbhdLt`.
* `LinkFrame.IsStableLogResolution.exists_controlsAt_nhds_levelFibre_of_lt`: step L13b with the threshold `θ`.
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

/-- **The uniform neighbourhood with threshold `θ`**: the points `u'` of the link of `A` with `e^(-M) < |b + π^M|_{u'}` and `|K_d(c)|_{u'} < θ |I|_{u'}^d`. -/
noncomputable def IsStableLogResolution.uniformNbhdLt
    (c : (hLR.localOpen hint hbinv hb0).U.toScheme.IdealSheafData) (d : ℕ) (θ : ℝ) :
    Set A.Link :=
  {u' | Real.exp (-(M : ℝ)) < u'.idealNorm (b ⊔ A.boundary ^ M)} ∩
    {u' | u'.idealNorm (compositeIdeal g I ((hLR.localOpen hint hbinv hb0).maxExt c) d) <
      θ * u'.idealNorm I ^ d}

/-- The uniform neighbourhood with threshold `θ` is open: norms of ideal sheaves are continuous on the link. -/
theorem IsStableLogResolution.isOpen_uniformNbhdLt
    (c : (hLR.localOpen hint hbinv hb0).U.toScheme.IdealSheafData) (d : ℕ) (θ : ℝ) :
    IsOpen (hLR.uniformNbhdLt hint hbinv hb0 c d θ) :=
  (isOpen_lt continuous_const (LinkPoint.continuous_idealNorm _)).inter
    (isOpen_lt (LinkPoint.continuous_idealNorm _)
      (continuous_const.mul ((LinkPoint.continuous_idealNorm _).pow d)))

/-- **The second condition read on `A_V`, with threshold `θ`.** Let `d` satisfy (P1) for `c`, and let `u` be a point of the link of `A_V` over `u'`. Then `|c|_u < θ` if and only if `|K_d(c)|_{u'} < θ |I|_{u'}^d`: the left side of the second condition is `|I|_{u'}^d |c|_u`, and `|I|_{u'} > 0`. -/
theorem IsStableLogResolution.idealNorm_lt_iff_of_liesOver
    {c : (hLR.localOpen hint hbinv hb0).U.toScheme.IdealSheafData} {d : ℕ}
    (hP : ∀ z, pullbackIdealAt g (compositeIdeal g I ((hLR.localOpen hint hbinv hb0).maxExt c) d) z =
      pullbackIdealAt g I z ^ d * stalkIdeal (Z := Y) ((hLR.localOpen hint hbinv hb0).maxExt c) z)
    (θ : ℝ) (u : (hLR.localFrame hint hbinv hb0).Link) (u' : A.Link)
    (hu : u.toBethPoint.LiesOver (hLR.localMap hint hbinv hb0) u'.toBethPoint) :
    u.idealNorm c < θ ↔
      u'.idealNorm (compositeIdeal g I ((hLR.localOpen hint hbinv hb0).maxExt c) d) <
        θ * u'.idealNorm I ^ d := by
  have := hLR.isIntegral
  have e : u'.toBethPoint = (u.toBethPoint.comap (hLR.localOpen hint hbinv hb0).U.ι).comap g :=
    hu.eq_comap.trans (BethPoint.comap_comp _ g u.toBethPoint)
  have h := idealNorm_comap_compositeIdeal_maxExt hint hLR.isStable hLR.isNormalizedBlowup
    (hLR.localOpen hint hbinv hb0) hP u.toBethPoint
  have h' : u'.idealNorm (compositeIdeal g I ((hLR.localOpen hint hbinv hb0).maxExt c) d) =
      u'.idealNorm I ^ d * u.idealNorm c := by
    rw [e]; exact h
  rw [h', mul_comm θ]
  exact (mul_lt_mul_iff_of_pos_left (pow_pos (idealNorm_pos hLR.isStable u') d)).symm

/-- **The level fibre lies in the uniform neighbourhood with threshold `θ`.** Let `b + π^M` be stable, `e^(-M) < |b|_m`, `d` such that `K_d(c)` is stable and (P1) holds for `c`, and `|c| < θ` at every point of the link of `A_V` over `m`. -/
theorem IsStableLogResolution.levelFibre_subset_uniformNbhdLt (hJ : A.IsStable J)
    (hbM : A.IsStable (b ⊔ A.boundary ^ M)) {m : A.Link} (hM : Real.exp (-(M : ℝ)) < m.idealNorm b)
    {c : (hLR.localOpen hint hbinv hb0).U.toScheme.IdealSheafData} {d : ℕ}
    (hK : A.IsStable (compositeIdeal g I ((hLR.localOpen hint hbinv hb0).maxExt c) d))
    (hP : ∀ z, pullbackIdealAt g (compositeIdeal g I ((hLR.localOpen hint hbinv hb0).maxExt c) d) z =
      pullbackIdealAt g I z ^ d * stalkIdeal (Z := Y) ((hLR.localOpen hint hbinv hb0).maxExt c) z)
    {θ : ℝ} (hcm : ∀ u : (hLR.localFrame hint hbinv hb0).Link,
      u.toBethPoint.LiesOver (hLR.localMap hint hbinv hb0) m.toBethPoint → u.idealNorm c < θ) :
    A.levelFibre m ⊆ hLR.uniformNbhdLt hint hbinv hb0 c d θ := by
  have h₁ : Real.exp (-(M : ℝ)) < m.idealNorm (b ⊔ A.boundary ^ M) := by
    rw [BethPoint.idealNorm_sup]
    exact hM.trans_le (le_max_left _ _)
  obtain ⟨u, hu⟩ := hLR.exists_liesOver_localMap hint hbinv hb0 hJ hbM m h₁
  have h₂ := (hLR.idealNorm_lt_iff_of_liesOver hint hbinv hb0 hP θ u m hu).1 (hcm u hu)
  intro w' hw'
  have hw : ∀ t, A.IsStable t → w'.idealNorm t = m.idealNorm t := hw'
  refine ⟨?_, ?_⟩
  · show Real.exp (-(M : ℝ)) < w'.idealNorm (b ⊔ A.boundary ^ M)
    rw [hw _ hbM]
    exact h₁
  · show w'.idealNorm (compositeIdeal g I ((hLR.localOpen hint hbinv hb0).maxExt c) d) <
      θ * w'.idealNorm I ^ d
    rw [hw _ hK, hw _ hLR.isStable]
    exact h₂

/-- **Control on a neighbourhood of a level fibre, with threshold `θ`** (step T1). Let `g` be a stable log resolution of `J (b + π^M)` along `I`, with `J` and `b + π^M` stable, and let `e^(-M) < |b|_m`. Let `σ` and `c` be stable ideals of `A_V`, with `|c| < θ` at every point of the link of `A_V` over `m`, and let `σ` be good at every point of the link of `A_V` where `|c| < θ`. Then there are a stable ideal `I'` of `A` and an open set `N` of the link containing the level fibre of `m` such that `I'` controls `J` at every point of `N`. -/
theorem IsStableLogResolution.exists_controlsAt_nhds_levelFibre_of_lt {p : ℕ} [Fact p.Prime]
    [CharP k p] (hJ : A.IsStable J) (hbM : A.IsStable (b ⊔ A.boundary ^ M)) {m : A.Link}
    (hM : Real.exp (-(M : ℝ)) < m.idealNorm b)
    {σ c : (hLR.localOpen hint hbinv hb0).U.toScheme.IdealSheafData}
    (hσ : (hLR.localFrame hint hbinv hb0).IsStable σ)
    (hc : (hLR.localFrame hint hbinv hb0).IsStable c) {θ : ℝ}
    (hcm : ∀ u : (hLR.localFrame hint hbinv hb0).Link,
      u.toBethPoint.LiesOver (hLR.localMap hint hbinv hb0) m.toBethPoint → u.idealNorm c < θ)
    (hgood : ∀ u : (hLR.localFrame hint hbinv hb0).Link, u.idealNorm c < θ →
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
  refine ⟨_, hK, hLR.uniformNbhdLt hint hbinv hb0 c (max d₁ d₂) θ,
    hLR.isOpen_uniformNbhdLt hint hbinv hb0 c _ θ,
    hLR.levelFibre_subset_uniformNbhdLt hint hbinv hb0 hJ hbM hM hKc hPc hcm, fun w' hw' => ?_⟩
  obtain ⟨u, hu⟩ := hLR.exists_liesOver_localMap hint hbinv hb0 hJ hbM w' hw'.1
  exact controlsAt_of_isGoodAt_of_invertible hint hLR.isStable hLR.isNormalizedBlowup
    (hLR.localOpen hint hbinv hb0) hσ hK hP3 u w' hu hJ hLR.invertible_left
    (hgood u ((hLR.idealNorm_lt_iff_of_liesOver hint hbinv hb0 hPc θ u w' hu).2 hw'.2))

end LinkFrame

end Singularity
