/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.TaylorPolynomial
import Singularity.Frames.CubeControlBaseChange
import Singularity.Frames.FrameSliceGluing
import Singularity.Frames.FrameSliceStable

/-!
# Control of the cleared substitution from control on the slice

Let `A` be a link frame over an F-finite field `k` of characteristic `p`, `T = S ⊔ {v}` with `v ∉ S`, and `q : X_T ⟶ X_S` the map of cube frames. Let `Ξ = ∑_{i ≤ K} Ξ_i 𝒪 t^i` be an ideal sheaf of `X_T` of Rees type, with `Ξ_i` the ideal of the coefficients of `t^i` (`coeffIdeal`), and let `r = ∑_{i ≤ K} Ξ_i^N a^{M i} b^{M (K - i)}` be its cleared substitution (`sliceIdeal`). This file proves the control form of part (C) of the plan for P2 (`LinkFrame.CubeSliceGluing`): if `s ▷_w a`, `s ▷_w b` and `s 𝒪 ▷_u Ξ` at a point `u ∈ L_T` over `w` on the slice `|t|_u^N |b|_w^M = |a|_w^M`, then `s ▷_w r`. This is the inequality `s ▷_w r` of clause 2 of P2.

## The proof

Let `f : Y ⟶ X_S` be the normalized blowup along `s` with the point `w₁` over `ŵ`, and `f' : Y' ⟶ X_T` its base change along `q`, the normalized blowup along `s 𝒪` (as in `LinkFrame.cubeControlBaseChange`). Let `ν` be a point of `Y'` over `û`, `x` its image in `Y`, and `R → R'` the map of local rings at their centres. Then `w₁ = x^θ` for some `θ > 0`.

* `R'` is a localization of `R[t]` (`isLocalization_stalk_of_isPullback`), with a log chart whose monomials are the images of the `e^c t^k` (`exists_logChart_stalk_of_isPullback`). So for `g ∈ Ξ_i R`, `g t^i ∈ Ξ R'` gives `τ(g)_m t^i ∈ Tc_{R'}(Ξ R')` for every Taylor coefficient `τ(g)_m` (`coeff_mul_mem_taylorCoeffIdeal`). With `σ = |t|_ν`, this is `|Tc_R(Ξ_i R)|_x σ^i ≤ |Tc_{R'}(Ξ R')|_ν ≤ |Ξ|_û = max_l |Ξ_l|_x σ^l`.
* `Tc` of a product lies in the product of the `Tc` (`taylorCoeffIdeal_mul_le`), so `|Tc_R(r R)|_x ≤ max_i |Tc_R(Ξ_i R)|_x^N |Tc_R(a R)|_x^{M i} |Tc_R(b R)|_x^{M (K - i)}`.
* With `|Tc_R(a R)|_x ≤ |a|_x` and `|Tc_R(b R)|_x ≤ |b|_x`, the substitution `σ^N |b|^M = |a|^M` on the norms (`slice_term_eq`) bounds this by `max_i |Ξ_i|_x^N |a|_x^{M i} |b|_x^{M (K - i)} = |r|_x`.

## Main results

* `Singularity.sup'_slice_le`: the bound on the norms behind the last step.
* `Singularity.seminormIdeal_taylorCoeffIdeal_sliceIdeal_le`: the bound on the Taylor coefficients of the cleared substitution.
* `Singularity.LinkFrame.CubeFrame.Restricts.controlsAt_sliceIdeal`: `s ▷_w r` from `s ▷_w a`, `s ▷_w b` and `s 𝒪 ▷_u Ξ` on the slice.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory Limits IsLocalRing MvPowerSeries

universe u

namespace Singularity

/-- The bound on the norms of the cleared substitution: if `T_i σ^i ≤ max_l X_l σ^l` for `i ≤ K`, `T_a ≤ α`, `T_b ≤ β` and `σ^N β^M = α^M` with `σ > 0`, then `max_i T_i^N T_a^{M i} T_b^{M (K - i)} ≤ max_i X_i^N α^{M i} β^{M (K - i)}`. -/
theorem sup'_slice_le {T X : ℕ → ℝ} (hT : ∀ i, 0 ≤ T i) (hX : ∀ i, 0 ≤ X i) {σ α β Ta Tb : ℝ}
    (hσ : 0 < σ) (hβ : 0 ≤ β) (hTa : 0 ≤ Ta) (hTb : 0 ≤ Tb) (ha : Ta ≤ α) (hb : Tb ≤ β)
    {M N K : ℕ} (h : σ ^ N * β ^ M = α ^ M)
    (hTX : ∀ i ≤ K, T i * σ ^ i ≤
      (Finset.range (K + 1)).sup' Finset.nonempty_range_add_one fun l => X l * σ ^ l) :
    (Finset.range (K + 1)).sup' Finset.nonempty_range_add_one
        (fun i => T i ^ N * Ta ^ (M * i) * Tb ^ (M * (K - i))) ≤
      (Finset.range (K + 1)).sup' Finset.nonempty_range_add_one
        (fun i => X i ^ N * α ^ (M * i) * β ^ (M * (K - i))) := by
  refine Finset.sup'_le _ _ fun i hi => ?_
  have hiK : i ≤ K := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [← slice_term_eq hX hσ.le hβ hiK h (Or.inl hσ)]
  have hTi := (le_div_iff₀ (pow_pos hσ i)).2 (hTX i hiK)
  have h0 := (hT i).trans hTi
  exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ (hT i) hTi N) (pow_le_pow_left₀ hTa ha _)
    (pow_nonneg hTa _) (pow_nonneg h0 _)) (pow_le_pow_left₀ hTb hb _) (pow_nonneg hTb _)
    (mul_nonneg (pow_nonneg h0 _) (pow_nonneg (hTa.trans ha) _))

section Taylor

variable {R σ : Type*} [CommRing R] {v : MulRingSeminorm R} (hv : ∀ x, v x ≤ 1)
  (τ : R →+* MvPowerSeries σ R)
include hv

/-- `|Tc(I J)| ≤ |Tc(I)| |Tc(J)|`. -/
theorem seminormIdeal_taylorCoeffIdeal_mul_le (I J : Ideal R) :
    seminormIdeal v (taylorCoeffIdeal τ (I * J)) ≤
      seminormIdeal v (taylorCoeffIdeal τ I) * seminormIdeal v (taylorCoeffIdeal τ J) := by
  rw [← seminormIdeal_mul hv]
  exact seminormIdeal_mono hv (taylorCoeffIdeal_mul_le τ I J)

/-- `|Tc(I^n)| ≤ |Tc(I)|^n`. -/
theorem seminormIdeal_taylorCoeffIdeal_pow_le (I : Ideal R) (n : ℕ) :
    seminormIdeal v (taylorCoeffIdeal τ (I ^ n)) ≤ seminormIdeal v (taylorCoeffIdeal τ I) ^ n := by
  rw [← seminormIdeal_pow hv]
  exact seminormIdeal_mono hv (taylorCoeffIdeal_pow_le τ I n)

end Taylor

/-- **The Taylor coefficients of the cleared substitution.** For a map `f : Y ⟶ X`, a point `y` of `Y`, a seminorm `v ≤ 1` and a map `τ` on the local ring at `y`, `|Tc(r 𝒪_y)| ≤ max_i |Tc(Ξ_i 𝒪_y)|^N |Tc(a 𝒪_y)|^{M i} |Tc(b 𝒪_y)|^{M (K - i)}` for `r = ∑_{i ≤ K} Ξ_i^N a^{M i} b^{M (K - i)}`. -/
theorem seminormIdeal_taylorCoeffIdeal_sliceIdeal_le {X Y : Scheme.{u}} (f : Y ⟶ X) (y : Y)
    {σ : Type*} {v : MulRingSeminorm (Y.presheaf.stalk y)} (hv : ∀ x, v x ≤ 1)
    (τ : Y.presheaf.stalk y →+* MvPowerSeries σ (Y.presheaf.stalk y))
    (Ξ : ℕ → X.IdealSheafData) (a b : X.IdealSheafData) (M N K : ℕ) :
    seminormIdeal v (taylorCoeffIdeal τ (pullbackIdealAt f (sliceIdeal Ξ a b M N K) y)) ≤
      (Finset.range (K + 1)).sup' Finset.nonempty_range_add_one fun i =>
        seminormIdeal v (taylorCoeffIdeal τ (pullbackIdealAt f (Ξ i) y)) ^ N *
          seminormIdeal v (taylorCoeffIdeal τ (pullbackIdealAt f a y)) ^ (M * i) *
            seminormIdeal v (taylorCoeffIdeal τ (pullbackIdealAt f b y)) ^ (M * (K - i)) := by
  have hsup (I J : X.IdealSheafData) :
      seminormIdeal v (taylorCoeffIdeal τ (pullbackIdealAt f (I ⊔ J) y)) =
        max (seminormIdeal v (taylorCoeffIdeal τ (pullbackIdealAt f I y)))
          (seminormIdeal v (taylorCoeffIdeal τ (pullbackIdealAt f J y))) := by
    rw [pullbackIdealAt, stalkIdeal_sup, Ideal.map_sup, taylorCoeffIdeal_sup, seminormIdeal_sup hv]
    rfl
  have hmul (I J : X.IdealSheafData) :
      seminormIdeal v (taylorCoeffIdeal τ (pullbackIdealAt f (I * J) y)) ≤
        seminormIdeal v (taylorCoeffIdeal τ (pullbackIdealAt f I y)) *
          seminormIdeal v (taylorCoeffIdeal τ (pullbackIdealAt f J y)) := by
    rw [pullbackIdealAt, stalkIdeal_mul, Ideal.map_mul]
    exact seminormIdeal_taylorCoeffIdeal_mul_le hv τ _ _
  have hpow (I : X.IdealSheafData) (n : ℕ) :
      seminormIdeal v (taylorCoeffIdeal τ (pullbackIdealAt f (I ^ n) y)) ≤
        seminormIdeal v (taylorCoeffIdeal τ (pullbackIdealAt f I y)) ^ n := by
    rw [pullbackIdealAt, stalkIdeal_pow, Ideal.map_pow]
    exact seminormIdeal_taylorCoeffIdeal_pow_le hv τ _ n
  have h0 (I : X.IdealSheafData) :
      0 ≤ seminormIdeal v (taylorCoeffIdeal τ (pullbackIdealAt f I y)) :=
    seminormIdeal_nonneg _
  rw [sliceIdeal]
  refine Finset.sup'_induction Finset.nonempty_range_add_one _
    (p := fun J => seminormIdeal v (taylorCoeffIdeal τ (pullbackIdealAt f J y)) ≤ _)
    (fun I hI J hJ => ?_) fun i hi => ?_
  · rw [hsup]
    exact max_le hI hJ
  · refine le_trans ?_ (Finset.le_sup' (fun i =>
      seminormIdeal v (taylorCoeffIdeal τ (pullbackIdealAt f (Ξ i) y)) ^ N *
        seminormIdeal v (taylorCoeffIdeal τ (pullbackIdealAt f a y)) ^ (M * i) *
          seminormIdeal v (taylorCoeffIdeal τ (pullbackIdealAt f b y)) ^ (M * (K - i))) hi)
    refine (hmul _ _).trans ?_
    refine mul_le_mul ((hmul _ _).trans ?_) (hpow _ _) (h0 _)
      (mul_nonneg (pow_nonneg (h0 _) _) (pow_nonneg (h0 _) _))
    exact mul_le_mul (hpow _ _) (hpow _ _) (h0 _) (pow_nonneg (h0 _) _)

namespace BethPoint

variable {Y : Scheme.{u}}

/-- `|I|_{x^θ} = |I|_x^θ` for a finitely generated ideal `I` of the local ring at the centre. -/
theorem norm_rpowPos (x : BethPoint Y) {θ : ℝ} (hθ : 0 < θ) {I : Ideal (Y.presheaf.stalk x.centre)}
    (hI : I.FG) : (x.rpowPos θ hθ).norm I = x.norm I ^ θ :=
  seminormIdeal_eq_rpow x.le_one hθ (fun _ => rfl) hI

/-- `|I|_{x^θ} ≤ |J|_{x^θ}` if and only if `|I|_x ≤ |J|_x`. -/
theorem norm_rpowPos_le_iff (x : BethPoint Y) {θ : ℝ} (hθ : 0 < θ)
    {I J : Ideal (Y.presheaf.stalk x.centre)} (hI : I.FG) (hJ : J.FG) :
    (x.rpowPos θ hθ).norm I ≤ (x.rpowPos θ hθ).norm J ↔ x.norm I ≤ x.norm J := by
  rw [norm_rpowPos x hθ hI, norm_rpowPos x hθ hJ]
  exact Real.rpow_le_rpow_iff (seminormIdeal_nonneg _) (seminormIdeal_nonneg _) hθ

end BethPoint

namespace LinkFrame

namespace CubeFrame

variable {p : ℕ} {k : Type u} [Field k] {A : LinkFrame.{u} k} {S T : Finset Patching.Var}
  {C' : A.CubeFrame T} {C : A.CubeFrame S} {q : C'.frame.X ⟶ C.frame.X}

/-- **Control of the cleared substitution from control on the slice** (the control form of part (C) of the plan for `CubeSliceGluing`). Let `A` be a link frame over an F-finite field `k` of characteristic `p`, `v ∈ T \ S`, and `Ξ = ∑_{i ≤ K} Ξ_i 𝒪 t_v^i` an ideal sheaf of `X_T` of Rees type with `Ξ_i = coeffIdeal q t_v Ξ i`. Let `u ∈ L_T` lie on the slice `|t_v|_u^N |b|_w^M = |a|_w^M` over `w = p_{ST}(u)`, for a stable ideal `s` of `A_S` and ideals `a`, `b`. If `s ▷_w a`, `s ▷_w b` and `s 𝒪_{X_T} ▷_u Ξ`, then `s ▷_w r` for the cleared substitution `r = ∑_{i ≤ K} Ξ_i^N a^{M i} b^{M (K - i)}`. -/
theorem Restricts.controlsAt_sliceIdeal [Fact p.Prime] [CharP k p] (hk : IsFFiniteField k p)
    (hq : C'.Restricts C q) {v : T} (hvS : (v : Patching.Var) ∉ S)
    {s a b : C.frame.X.IdealSheafData} (hs : C.frame.IsStable s)
    {Ξ : C'.frame.X.IdealSheafData} {K : ℕ}
    (hK : Ξ = C'.reesIdeal q v (coeffIdeal q (C'.coord v) Ξ) K) {M N : ℕ}
    {u : C'.frame.Link} (hu : u ∈ C'.cubeLink)
    (h : C'.coordNorm v u ^ N * (restrictLink hq u).idealNorm b ^ M =
      (restrictLink hq u).idealNorm a ^ M)
    (hsa : C.ControlsAt p s a (restrictLink hq u)) (hsb : C.ControlsAt p s b (restrictLink hq u))
    (hsΞ : C'.ControlsAt p (s.comap q) Ξ u) :
    C.ControlsAt p s (sliceIdeal (coeffIdeal q (C'.coord v) Ξ) a b M N K) (restrictLink hq u) := by
  set Ξs := coeffIdeal q (C'.coord v) Ξ
  have hu' := restrictLink_mem_cubeLink hq hu
  obtain ⟨Y, f, hf, w₁, hw₁, C₁, n₁, b₁, hb₁, τ₁, hτ₁, hlea⟩ := hsa
  have : LocallyOfFiniteType C.frame.toBase := IsVariety.finiteType
  have : QuasiCompact C.frame.toBase := IsVariety.quasiCompact
  have : IsLocallyNoetherian C.frame.X := LocallyOfFiniteType.isLocallyNoetherian C.frame.toBase
  have : LocallyOfFiniteType C'.frame.toBase := IsVariety.finiteType
  have : QuasiCompact C'.frame.toBase := IsVariety.quasiCompact
  have : IsLocallyNoetherian C'.frame.X := LocallyOfFiniteType.isLocallyNoetherian C'.frame.toBase
  have := hf.isProper
  have := hf.isLocallyNoetherian
  have hf' := isNormalizedBlowup_pullback_snd hq hf
  have := hf'.isProper
  have := hf'.isLocallyNoetherian
  have := hf'.isIso_restrict_supportCompl C'.frame.isIntegrallyClosed
  have hsadm := C.isAdmissible_cubeBoundary_of_isStable hs
  have hs'adm := C'.isAdmissible_cubeBoundary_of_isStable (hq.isStable (stalkIdeal_comap s q) hs)
  set f' := pullback.snd f q
  set g := pullback.fst f q
  -- A point `ν` of `Y'` over `û`, and its image `x` in `Y`.
  obtain ⟨ν, hν⟩ := LinkPoint.comap_surjective f' (U := supportCompl (s.comap q))
    (π := C'.cubeBoundary)
    (fun z hz => show z ∈ ((s.comap q).support : Set _)ᶜ from fun hzI => hz (hs'adm hzI))
    (C'.rescaleLink ⟨u, hu⟩)
  have hνu : ν.toBethPoint.LiesOver f' (C'.rescale u) := by
    have h : ν.toBethPoint.comap f' = C'.rescale u := congrArg LinkPoint.toBethPoint hν
    rw [← h]
    exact BethPoint.liesOver_comap _ _
  set y' := ν.centre
  set x := ν.toBethPoint.comap g
  have hx : x.LiesOver f ((C'.rescale u).comap q) := by
    have h := hνu.comp (BethPoint.liesOver_comap q (C'.rescale u))
    rw [← pullback.condition] at h
    exact h.comap_of_comp
  -- `w₁ = x^θ`.
  have ha := C'.one_add_shift_pos u
  have hb := C.one_add_shift_pos (restrictLink hq u)
  set θ := (1 / (1 + C.shift (restrictLink hq u))) / (1 / (1 + C'.shift u))
  have ht : 0 < θ := by positivity
  have e : ((C'.rescale u).comap q).rpowPos θ ht = C.rescale (restrictLink hq u) :=
    BethPoint.rpowPos_comap_rpow q u.toBethPoint _ _ _ _ ht
  have hxw := hx.rpowPos ht
  rw [e] at hxw
  obtain rfl := BethPoint.eq_of_liesOver_of_isNormalizedBlowup C.frame.isIntegrallyClosed hsadm hf
    (w := C.rescaleLink ⟨_, hu'⟩) hw₁ hxw
  have hfg (I : Ideal (Y.presheaf.stalk x.centre)) : I.FG := IsNoetherian.noetherian _
  -- The norms on the slice at `w̃ = q(û)`, with the exponent `e = 1 / (1 + c(u))`.
  set ε := 1 / (1 + C'.shift u)
  have hε : 0 < ε := by positivity
  have hwt (J : C.frame.X.IdealSheafData) :
      ((C'.rescale u).comap q).idealNorm J = (restrictLink hq u).idealNorm J ^ ε := by
    rw [BethPoint.idealNorm_comap, idealNorm_rescale, ← BethPoint.idealNorm_comap]
    rfl
  have hσ : 0 < C'.coordNorm v u := (Real.exp_pos _).trans_le (hu v)
  set σ := C'.coordNorm v u ^ ε
  have hσ' : 0 < σ := Real.rpow_pos_of_pos hσ ε
  have hslice : σ ^ N * ((C'.rescale u).comap q).idealNorm b ^ M =
      ((C'.rescale u).comap q).idealNorm a ^ M := by
    have h' := congrArg (· ^ ε) h
    rw [Real.mul_rpow (pow_nonneg hσ.le _) (pow_nonneg (BethPoint.idealNorm_nonneg _ _) _),
      ← Real.rpow_pow_comm hσ.le, ← Real.rpow_pow_comm (BethPoint.idealNorm_nonneg _ _),
      ← Real.rpow_pow_comm (BethPoint.idealNorm_nonneg _ _)] at h'
    rw [hwt, hwt]
    exact h'
  have hrees : (C'.rescale u).idealNorm Ξ =
      (Finset.range (K + 1)).sup' Finset.nonempty_range_add_one fun l =>
        ((C'.rescale u).comap q).idealNorm (Ξs l) * σ ^ l := by
    rw [idealNorm_rescale]
    conv_lhs => rw [hK]
    rw [C'.idealNorm_reesIdeal v Ξs K (BethPoint.liesOver_comap q u.toBethPoint),
      sup'_comp_of_monotoneOn _ (fun l => mul_nonneg (BethPoint.idealNorm_nonneg _ _)
        (pow_nonneg hσ.le _)) fun c hc d _ hcd => Real.rpow_le_rpow hc hcd hε.le]
    refine Finset.sup'_congr _ rfl fun l _ => ?_
    rw [Function.comp_apply, Real.mul_rpow (BethPoint.idealNorm_nonneg _ _) (pow_nonneg hσ.le _),
      Real.rpow_pow_comm hσ.le, hwt]
    rfl
  -- `|Tc(a)|_x ≤ |a|_x` and `|Tc(b)|_x ≤ |b|_x`.
  have hTa : x.norm (taylorCoeffIdeal τ₁ (pullbackIdealAt f a (x.rpowPos θ ht).centre)) ≤
      x.norm (pullbackIdealAt f a (x.rpowPos θ ht).centre) :=
    (BethPoint.norm_rpowPos_le_iff x ht (hfg _) (hfg _)).1 hlea
  have hTb : x.norm (taylorCoeffIdeal τ₁ (pullbackIdealAt f b (x.rpowPos θ ht).centre)) ≤
      x.norm (pullbackIdealAt f b (x.rpowPos θ ht).centre) := by
    obtain ⟨Yb, fb, hfb, wb, hwb, Cb, nb, bb, hbb, τb, hτb, hleb⟩ := hsb
    have e₁ := norm_taylorCoeffIdeal_eq_of_liesOver C.frame.isIntegrallyClosed k hk C.frame.toBase
      (isNowhereDense_support_of_invertible C.cubeBoundary_invertible) hsadm
      (w := C.rescaleLink ⟨_, hu'⟩) hf hfb hxw hwb C₁ hb₁ hτ₁ Cb hbb hτb b
    refine (BethPoint.norm_rpowPos_le_iff x ht (hfg _) (hfg _)).1 (e₁.trans_le (hleb.trans_eq ?_))
    rw [hwb.norm_pullbackIdealAt]
    exact (hxw.norm_pullbackIdealAt b).symm
  -- The log chart and the log Taylor map at `y'`.
  have hpb : IsPullback (C'.sdiffCoords S) q (𝔸(ULift.{u} ↥(T \ S); A.X) ↘ A.X) C.proj := by
    obtain ⟨h, hproj, hcoord, -⟩ := hq
    obtain rfl : q = CubeFrame.restrictMap C' C h :=
      C.hom_ext (by simp [CubeFrame.restrictMap, hproj])
        fun v => by simp [CubeFrame.restrictMap, hcoord]
    exact CubeFrame.isPullback_restrictMap C' C h
  have hsq : IsPullback (f' ≫ C'.sdiffCoords S) g (𝔸(ULift.{u} ↥(T \ S); A.X) ↘ A.X)
      (f ≫ C.proj) :=
    (IsPullback.of_hasPullback f q).flip.paste_horiz hpb
  set φ := (g.stalkMap y').hom
  have hbd : pullbackIdealAt f' C'.cubeBoundary y' =
      (pullbackIdealAt f C.cubeBoundary (g y')).map φ * Ideal.span {(∏ v,
        (pullback f q).presheaf.germ ⊤ y' trivial
          ((f' ≫ C'.sdiffCoords S).appTop (AffineSpace.coord A.X v)))} := by
    rw [pullbackIdealAt, hq.stalkIdeal_cubeBoundary_sdiff, Ideal.map_mul, ← pullbackIdealAt_comp,
      ← pullback.condition, pullbackIdealAt_comp, Ideal.map_span, Set.image_singleton, map_prod]
    refine congrArg (fun a => _ * Ideal.span {a}) (Finset.prod_congr rfl fun v _ => ?_)
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    exact Scheme.Hom.germ_stalkMap_apply f' ⊤ y' trivial _
  let φk : k →+* Y.presheaf.stalk (g y') := ((Scheme.ΓSpecIso (.of k)).inv ≫
    (f ≫ C.frame.toBase).appTop ≫ Y.presheaf.germ ⊤ (g y') trivial).hom
  have : CharP (Y.presheaf.stalk (g y')) p := charP_of_injective_ringHom φk.injective p
  let : Algebra (ZMod p) (Y.presheaf.stalk (g y')) := ZMod.algebra _ _
  obtain ⟨C₂, hmono₂⟩ := exists_logChart_stalk_of_isPullback hsq y' (ZMod p) C₁ _
    (congrArg Ideal.radical hbd)
  obtain ⟨n₂, b₂, hb₂⟩ := exists_isAbsolutePBasis_lift k hk (f' ≫ C'.frame.toBase) y'
  have hL₂ := hasLogLifting_comap k hk (f' ≫ C'.frame.toBase) (fun y => (hf'.isNormal y).1) f'
    C'.cubeBoundary y' C₂ b₂ hb₂
  have hp₂ := natCast_eq_zero_stalk k (f' ≫ C'.frame.toBase) y'
  obtain ⟨τ₂, hτ₂, -⟩ := C₂.existsUnique_isLogTaylorMap hL₂ hp₂
  -- `|Tc(Ξ R')|_ν ≤ |Ξ|_û`.
  have hTΞ : ν.norm (taylorCoeffIdeal τ₂ (pullbackIdealAt f' Ξ y')) ≤
      (C'.rescale u).idealNorm Ξ := by
    obtain ⟨Y'', f'', hf'', w'', hw'', C'', n'', b'', hb'', τ'', hτ'', hleΞ⟩ := hsΞ
    rw [← norm_taylorCoeffIdeal_eq_of_liesOver C'.frame.isIntegrallyClosed k hk C'.frame.toBase
      (isNowhereDense_support_of_invertible C'.cubeBoundary_invertible) hs'adm
      (w := C'.rescaleLink ⟨u, hu⟩) hf'' hf' hw'' hνu C'' hb'' hτ'' C₂ hb₂ hτ₂ Ξ,
      ← hw''.norm_pullbackIdealAt]
    exact hleΞ
  -- The ring map `R[t] → R'`.
  set jv : ULift.{u} ↥(T \ S) := ⟨⟨v, Finset.mem_sdiff.2 ⟨v.2, hvS⟩⟩⟩
  set t' := (pullback f q).presheaf.germ ⊤ y' trivial (f'.appTop (C'.coord v))
  set ψ := pullbackStalkHom (f' ≫ C'.sdiffCoords S) g y'
  have hψX : ψ (MvPolynomial.X jv) = t' := by
    have hc : (C'.sdiffCoords S).appTop (AffineSpace.coord A.X jv) = C'.coord v := by
      simp only [sdiffCoords, AffineSpace.homOfVector_appTop_coord]
      rfl
    rw [pullbackStalkHom_X, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hc]
  let φ₁ : Y.presheaf.stalk (x.rpowPos θ ht).centre →+* (pullback f q).presheaf.stalk y' := φ
  have hψ0 (c : Y.presheaf.stalk (g y')) (i : ℕ) :
      ψ (MvPolynomial.C c * MvPolynomial.X jv ^ i) = φ c * t' ^ i := by
    rw [map_mul, map_pow, hψX]
    exact congrArg (· * t' ^ i) (pullbackStalkHom_C _ _ _ c)
  let : Algebra (MvPolynomial (ULift.{u} ↥(T \ S)) (Y.presheaf.stalk (x.rpowPos θ ht).centre))
    ((pullback f q).presheaf.stalk y') := ψ.toAlgebra
  have : IsLocalization.AtPrime ((pullback f q).presheaf.stalk y')
      ((maximalIdeal _).comap (algebraMap (MvPolynomial (ULift.{u} ↥(T \ S))
        (Y.presheaf.stalk (x.rpowPos θ ht).centre)) ((pullback f q).presheaf.stalk y'))) :=
    isLocalization_stalk_of_isPullback hsq y'
  have hψ (c : Y.presheaf.stalk (x.rpowPos θ ht).centre) (i : ℕ) :
      algebraMap (MvPolynomial (ULift.{u} ↥(T \ S)) (Y.presheaf.stalk (x.rpowPos θ ht).centre))
        ((pullback f q).presheaf.stalk y') (MvPolynomial.C c * MvPolynomial.X jv ^ i) =
          φ₁ c * t' ^ i :=
    hψ0 c i
  -- `t' 𝒪_{y'}` is the stalk of `(t_v)`, and `|t'|_ν = σ`.
  have hspan : pullbackIdealAt f' (Scheme.IdealSheafData.ofIdealTop (Ideal.span {C'.coord v}))
      y' = Ideal.span {t'} := by
    rw [pullbackIdealAt, stalkIdeal_ofIdealTop_span_singleton, Ideal.map_span, Set.image_singleton]
    exact congrArg (fun z => Ideal.span {z}) (Scheme.Hom.germ_stalkMap_apply f' ⊤ y' trivial _)
  have hσt : ν.seminorm t' = σ := by
    have h1 := hνu.norm_pullbackIdealAt
      (Scheme.IdealSheafData.ofIdealTop (Ideal.span {C'.coord v}))
    rw [idealNorm_rescale, ← coordNorm_eq_idealNorm] at h1
    refine Eq.trans ?_ h1
    change _ = seminormIdeal _ _
    rw [hspan, ← Finset.coe_singleton, seminormIdeal_span ν.le_one _ (Finset.singleton_nonempty _),
      Finset.sup'_singleton]
  -- `g ∈ Ξ_i R` gives `g t'^i ∈ Ξ R'`.
  have hJy (J : C.frame.X.IdealSheafData) :
      pullbackIdealAt f' (J.comap q) y' = (pullbackIdealAt f J (x.rpowPos θ ht).centre).map φ₁ := by
    rw [pullbackIdealAt, stalkIdeal_comap, ← pullbackIdealAt_comp, ← pullback.condition,
      pullbackIdealAt_comp]
    rfl
  have hΞi (i : ℕ) {c : Y.presheaf.stalk (x.rpowPos θ ht).centre} (hc : c ∈ pullbackIdealAt f (Ξs i) (x.rpowPos θ ht).centre) :
      φ₁ c * t' ^ i ∈ pullbackIdealAt f' Ξ y' := by
    have h1 : φ₁ c ∈ pullbackIdealAt f' ((Ξs i).comap q) y' := by
      rw [hJy]
      exact Ideal.mem_map_of_mem _ hc
    have h2 : t' ^ i ∈ pullbackIdealAt f'
        (Scheme.IdealSheafData.ofIdealTop (Ideal.span {C'.coord v}) ^ i) y' := by
      rw [pullbackIdealAt, stalkIdeal_pow, Ideal.map_pow, ← pullbackIdealAt, hspan]
      exact Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) i
    refine Ideal.map_mono (stalkIdeal_mono (comap_coeffIdeal_mul_le q (C'.coord v) Ξ i) _) ?_
    rw [stalkIdeal_mul, Ideal.map_mul]
    exact Ideal.mul_mem_mul h1 h2
  -- `g ∈ Ξ_i R` gives `τ(g)_m t'^i ∈ Tc(Ξ R')`.
  have hle (i : ℕ) : ∀ c ∈ taylorCoeffIdeal τ₁ (pullbackIdealAt f (Ξs i) (x.rpowPos θ ht).centre),
      φ₁ c * t' ^ i ∈ taylorCoeffIdeal τ₂ (pullbackIdealAt f' Ξ y') := by
    intro c hc
    unfold taylorCoeffIdeal at hc
    induction hc using Submodule.span_induction with
    | mem c hc =>
      obtain ⟨d, hd, m, rfl⟩ := hc
      have h1 := coeff_mul_mem_taylorCoeffIdeal hτ₁ hL₂ hp₂ hτ₂ hmono₂
        (Submonoid.pow_mem _ (Submonoid.subset_closure (Set.mem_range_self jv)) i)
        (J := pullbackIdealAt f' Ξ y') (x := d) (by rw [hψ]; exact hΞi i hd) m
      rwa [hψ] at h1
    | zero =>
      rw [map_zero, zero_mul]
      exact zero_mem _
    | add c d _ _ hc hd =>
      rw [map_add, add_mul]
      exact add_mem hc hd
    | smul r c _ hc =>
      rw [smul_eq_mul, map_mul, mul_assoc]
      exact Ideal.mul_mem_left _ _ hc
  -- `|Tc(Ξ_i R)|_x σ^i ≤ max_l |Ξ_l|_x σ^l`.
  have hTX (i : ℕ) : x.norm (taylorCoeffIdeal τ₁ (pullbackIdealAt f (Ξs i) (x.rpowPos θ ht).centre)) * σ ^ i ≤
      (Finset.range (K + 1)).sup' Finset.nonempty_range_add_one fun l =>
        ((C'.rescale u).comap q).idealNorm (Ξs l) * σ ^ l := by
    rw [← hrees]
    refine le_trans ?_ hTΞ
    have hle' : (taylorCoeffIdeal τ₁ (pullbackIdealAt f (Ξs i) (x.rpowPos θ ht).centre)).map φ₁ *
        Ideal.span {t' ^ i} ≤ taylorCoeffIdeal τ₂ (pullbackIdealAt f' Ξ y') := by
      rw [Ideal.mul_le]
      intro c hc e he
      obtain ⟨e, rfl⟩ := Ideal.mem_span_singleton'.1 he
      rw [mul_left_comm]
      refine Ideal.mul_mem_left _ e ?_
      unfold Ideal.map at hc
      induction hc using Submodule.span_induction with
      | mem c hc =>
        obtain ⟨c, hc, rfl⟩ := hc
        exact hle i c hc
      | zero => simp
      | add c d _ _ hc hd =>
        rw [add_mul]
        exact add_mem hc hd
      | smul r c _ hc =>
        rw [smul_eq_mul, mul_assoc]
        exact Ideal.mul_mem_left _ _ hc
    have hn := seminormIdeal_mono ν.le_one hle'
    have hsp : seminormIdeal ν.seminorm (Ideal.span {t' ^ i}) = σ ^ i := by
      rw [← Finset.coe_singleton, seminormIdeal_span ν.le_one _ (Finset.singleton_nonempty _),
        Finset.sup'_singleton, map_pow, hσt]
    have e2 := seminormIdeal_map_eq (v := x.seminorm) (φ := φ₁) ν.le_one (fun _ => rfl)
      (taylorCoeffIdeal τ₁ (pullbackIdealAt f (Ξs i) (x.rpowPos θ ht).centre))
    rw [seminormIdeal_mul ν.le_one, hsp] at hn
    refine le_trans (le_of_eq ?_) hn
    exact congrArg (· * σ ^ i) e2.symm
  -- The bound on the norms.
  refine ⟨Y, f, hf, x.rpowPos θ ht, hw₁, C₁, n₁, b₁, hb₁, τ₁, hτ₁, ?_⟩
  refine (BethPoint.norm_rpowPos_le_iff x ht (hfg _) (hfg _)).2 ?_
  have hwt0 (J : C.frame.X.IdealSheafData) : 0 ≤ ((C'.rescale u).comap q).idealNorm J :=
    BethPoint.idealNorm_nonneg _ _
  have hx0 (I : Ideal (Y.presheaf.stalk x.centre)) : 0 ≤ x.norm I := seminormIdeal_nonneg _
  refine le_of_le_of_eq ?_ (hx.norm_pullbackIdealAt _).symm
  rw [BethPoint.idealNorm_sliceIdeal]
  refine (seminormIdeal_taylorCoeffIdeal_sliceIdeal_le f _ x.le_one τ₁ Ξs a b M N K).trans ?_
  exact sup'_slice_le (fun i => hx0 _) (fun i => hwt0 _) hσ' (hwt0 b) (hx0 _) (hx0 _)
    (hTa.trans_eq (hx.norm_pullbackIdealAt a)) (hTb.trans_eq (hx.norm_pullbackIdealAt b)) hslice
    fun i _ => hTX i

end CubeFrame

end LinkFrame

end Singularity
