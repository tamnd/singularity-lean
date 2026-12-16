/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.CommonRefinement
import Singularity.Control.TransferModel
import Singularity.Frames.CubeLogRegular
import Singularity.Frames.CubeNormalizedBlowup
import Singularity.Frames.CubeRestrict
import Singularity.Frames.FrameGauss
import Singularity.Frames.FrameVis
import Singularity.Frames.LocalBox
import Singularity.Frames.NonValuativePatching
import Singularity.Statements.FramePatching

/-!
# The base change of control between cube frames

Let `A` be a link frame over an F-finite field `k` of characteristic `p`, `S ⊆ T` finite sets of variables and `q : X_T ⟶ X_S` a map of cube frames. This file proves `LinkFrame.CubeControlBaseChange`, the base change of control in part (a) of Statement P of Volume 10 of the handbook: if `u ∈ L_T` lies over the point `w = p_{ST}(u)` of `L_S` and `I ▷_w J` on the cube `A_S`, then `I 𝒪_{X_T} ▷_u J 𝒪_{X_T}` on the cube `A_T`. The paragraph after Proposition 11.3.2 of the book asks for the base change of log regularity and a comparison of Taylor coefficient ideals.

## The proof

Let `f : Y ⟶ X_S` be the normalized blowup along `I` with a point `w₁` over the rescaled point `ŵ` at which `J` is controlled. Its base change `f' : Y' ⟶ X_T` is the normalized blowup along `I 𝒪_{X_T}` (`LinkFrame.CubeFrame.isNormalizedBlowup_pullback_snd`), with projection `g : Y' ⟶ Y`.

* The rescaled point `û` lifts to a point `v` of `Y'` (Theorem 7.3.5, `LinkPoint.comap_surjective`). Its image `x` in `Y` lies over `q(û)`, and `ŵ = q(û)^t` with `t = (1 + c(u)) / (1 + c(w))`, so `x^t` lies over `ŵ`. A point of the link has only one point over it on a normalized blowup, so `w₁ = x^t`, and `|Tc(J)|_x ≤ |J|_x` at `x` itself.
* `Y'` is a base change of `𝔸^{T \ S} × X ⟶ X` along `Y ⟶ X`, and the boundary of `A_T` is the boundary of `A_S` times the new coordinates (`LinkFrame.CubeFrame.Restricts.stalkIdeal_cubeBoundary_sdiff`). So the local ring of `Y'` at the centre of `v` is log regular (`isLogRegular_stalk_of_isPullback`, Statement P(a2)).
* Lemma 9.3.6 (`seminormIdeal_taylorCoeffIdeal_map_le_of_finiteType`) along the map of local rings of `g` gives `|Tc(J 𝒪_{Y'})|_v ≤ |Tc(J) 𝒪_{Y'}|_v = |Tc(J)|_x ≤ |J|_x = |J 𝒪_{Y'}|_v`.

## Main results

* `Singularity.BethPoint.rpowPos_comap_rpow`: `((w^a)|_f)^{b/a} = (w|_f)^b`.
* `Singularity.prod_eq_prod_mul_prod_sdiff`: a product over `T` is the product over `S` times the product over `T \ S`.
* `Singularity.LinkFrame.CubeFrame.Restricts.stalkIdeal_cubeBoundary_sdiff`: the boundary `π_T` of `A_T` is the pullback of `π_S` times the coordinates `t_v`, `v ∈ T \ S`.
* `Singularity.LinkFrame.cubeControlBaseChange`: control is preserved by the base change of cube frames.
* `Singularity.LinkFrame.frameVis_res_of_isFFiniteField`: (V5) of Definition 10.1.2 for the patching system `G(A)` of Definition 11.3.1, with no open hypothesis.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory Limits IsLocalRing

universe u

namespace Singularity

namespace BethPoint

variable {X Y : Scheme.{u}}

/-- The restriction along `f` of the power `w^a`, raised to the power `b / a`, is the power `b` of the restriction of `w`. -/
theorem rpowPos_comap_rpow (f : Y ⟶ X) (w : BethPoint Y) {a b : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hb : 0 < b) (hb1 : b ≤ 1) (ht : 0 < b / a) :
    ((w.rpow a ha ha1).comap f).rpowPos (b / a) ht = (w.comap f).rpow b hb hb1 := by
  obtain ⟨c, s, h₁, h₂⟩ := w
  change BethPoint.mk (f c) _ _ _ = BethPoint.mk (f c) _ _ _
  congr 1
  ext g
  change (s ((f.stalkMap c).hom g) ^ a) ^ (b / a) = s ((f.stalkMap c).hom g) ^ b
  rw [← Real.rpow_mul (apply_nonneg _ _), mul_div_cancel₀ _ ha.ne']

end BethPoint

/-- A product over `T` is the product over `S ⊆ T` times the product over `T \ S`. -/
theorem prod_eq_prod_mul_prod_sdiff {M : Type*} [CommMonoid M] {S T : Finset Patching.Var}
    (h : S ⊆ T) (f : T → M) :
    ∏ v, f v = (∏ v : S, f ⟨v, h v.2⟩) *
      ∏ v : ULift.{u} ↥(T \ S), f ⟨v.down, (Finset.mem_sdiff.1 v.down.2).1⟩ := by
  classical
  let F : Patching.Var → M := fun x => if hx : x ∈ T then f ⟨x, hx⟩ else 1
  calc ∏ v, f v = ∏ x ∈ T, F x := by
        rw [← Finset.prod_coe_sort T F]
        exact Finset.prod_congr rfl fun v _ => by simp [F]
    _ = (∏ x ∈ S, F x) * ∏ x ∈ T \ S, F x := (Finset.prod_sdiff h).symm.trans (mul_comm _ _)
    _ = _ := by
        rw [← Finset.prod_coe_sort S F, ← Finset.prod_coe_sort (T \ S) F]
        congr 1
        · exact Finset.prod_congr rfl fun v _ => by simp [F, h v.2]
        · exact Fintype.prod_equiv Equiv.ulift.symm _ _ fun v => by simp [F, (Finset.mem_sdiff.1 v.2).1]

namespace LinkFrame

namespace CubeFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} {S T : Finset Patching.Var}
  {C' : A.CubeFrame T} {C : A.CubeFrame S} {q : C'.frame.X ⟶ C.frame.X}

/-- The boundary `π_T = π ∏_{v ∈ T} t_v` of `A_T` is the pullback along `q` of the boundary `π_S` of `A_S` times the coordinates `t_v` for `v ∈ T \ S`: `q` pulls back `π` to `π` and `t_v` to `t_v` for `v ∈ S`. -/
theorem Restricts.stalkIdeal_cubeBoundary_sdiff (hq : C'.Restricts C q) (z : C'.frame.X) :
    stalkIdeal C'.cubeBoundary z = pullbackIdealAt q C.cubeBoundary z *
      Ideal.span {(∏ v, C'.frame.X.presheaf.germ ⊤ z trivial
        ((C'.sdiffCoords S).appTop (AffineSpace.coord A.X v)))} := by
  obtain ⟨h, -, hcoord, -⟩ := id hq
  rw [pullbackIdealAt, cubeBoundary, cubeBoundary, stalkIdeal_mul, stalkIdeal_mul,
    stalkIdeal_ofIdealTop_span_singleton, stalkIdeal_ofIdealTop_span_singleton,
    hq.stalkIdeal_boundary, pullbackIdealAt, Ideal.map_mul, Ideal.map_span, Set.image_singleton,
    mul_assoc, Ideal.span_singleton_mul_span_singleton]
  refine congrArg (fun a : C'.frame.X.presheaf.stalk z => _ * Ideal.span {a}) ?_
  have e : (q.stalkMap z).hom (C.frame.X.presheaf.germ ⊤ (q z) trivial (∏ v, C.coord v)) =
      C'.frame.X.presheaf.germ ⊤ z trivial (q.appTop (∏ v, C.coord v)) :=
    Scheme.Hom.germ_stalkMap_apply q ⊤ z trivial _
  rw [e, prod_eq_prod_mul_prod_sdiff h C'.coord]
  simp only [map_prod, map_mul, hcoord, sdiffCoords, AffineSpace.homOfVector_appTop_coord]
  rfl

end CubeFrame

variable {p : ℕ} {k : Type u} [Field k]

/-- **Part (a) of Statement P, the base change of control between cube frames** (`LinkFrame.CubeControlBaseChange`). Let `A` be a link frame over an F-finite field `k` of characteristic `p`. If `u ∈ L_T` lies over the point `w` of `L_S` and `I ▷_w J` on the cube `A_S`, then `I 𝒪_{X_T} ▷_u J 𝒪_{X_T}` on the cube `A_T`. The normalized blowup of `X_T` along `I 𝒪_{X_T}` is the base change `Y'` of the normalized blowup `Y` of `X_S` along `I`. The point of `Y` under a lift `v` of `û` to `Y'` is, up to a power, the point of `Y` over `ŵ` at which `J` is controlled. The local ring of `Y'` at the centre of `v` is log regular by Statement P(a2), and Lemma 9.3.6 along the map of local rings `𝒪_Y → 𝒪_{Y'}` compares the Taylor coefficient ideals. -/
theorem cubeControlBaseChange [Fact p.Prime] [CharP k p] (hk : IsFFiniteField k p)
    (A : LinkFrame.{u} k) : A.CubeControlBaseChange p := by
  intro S T C C' q hq I J hI _ I' J' hI' hJ' u w hu hwu hc
  obtain rfl : I' = I.comap q :=
    have h z := (hI' z).trans (stalkIdeal_comap I q z).symm
    le_antisymm (le_of_stalkIdeal_le fun z => (h z).le) (le_of_stalkIdeal_le fun z => (h z).ge)
  obtain rfl : J' = J.comap q :=
    have h z := (hJ' z).trans (stalkIdeal_comap J q z).symm
    le_antisymm (le_of_stalkIdeal_le fun z => (h z).le) (le_of_stalkIdeal_le fun z => (h z).ge)
  -- `w` is the restriction `p_{ST}(u)`.
  obtain rfl : w = CubeFrame.restrictLink hq u := by
    obtain ⟨wb, hwb⟩ := w
    obtain rfl : wb = u.toBethPoint.comap q := hwu.eq_comap
    rfl
  have hu' := CubeFrame.restrictLink_mem_cubeLink hq hu
  obtain ⟨Y, f, hf, w₁, hw₁, C₁, n₁, b₁, hb₁, τ₁, hτ₁, hle⟩ := hc
  have : LocallyOfFiniteType C.frame.toBase := IsVariety.finiteType
  have : QuasiCompact C.frame.toBase := IsVariety.quasiCompact
  have : IsLocallyNoetherian C.frame.X := LocallyOfFiniteType.isLocallyNoetherian C.frame.toBase
  have : LocallyOfFiniteType C'.frame.toBase := IsVariety.finiteType
  have : QuasiCompact C'.frame.toBase := IsVariety.quasiCompact
  have : IsLocallyNoetherian C'.frame.X := LocallyOfFiniteType.isLocallyNoetherian C'.frame.toBase
  have := hf.isProper
  have := hf.isLocallyNoetherian
  have hf' := CubeFrame.isNormalizedBlowup_pullback_snd hq hf
  have := hf'.isProper
  have := hf'.isLocallyNoetherian
  have := hf'.isIso_restrict_supportCompl C'.frame.isIntegrallyClosed
  have hIadm := C.isAdmissible_cubeBoundary_of_isStable hI
  have hI'adm := C'.isAdmissible_cubeBoundary_of_isStable (hq.isStable (stalkIdeal_comap I q) hI)
  set f' := pullback.snd f q
  set g := pullback.fst f q
  -- A point `v` of `Y'` over `û`, and its image `x` in `Y`.
  obtain ⟨v, hv⟩ := LinkPoint.comap_surjective f' (U := supportCompl (I.comap q))
    (π := C'.cubeBoundary)
    (fun z hz => show z ∈ ((I.comap q).support : Set _)ᶜ from fun hzI => hz (hI'adm hzI))
    (C'.rescaleLink ⟨u, hu⟩)
  have hvu : v.toBethPoint.LiesOver f' (C'.rescale u) := by
    have h : v.toBethPoint.comap f' = C'.rescale u := congrArg LinkPoint.toBethPoint hv
    rw [← h]
    exact BethPoint.liesOver_comap _ _
  set y' := v.centre
  set x := v.toBethPoint.comap g
  have hx : x.LiesOver f ((C'.rescale u).comap q) := by
    have h := hvu.comp (BethPoint.liesOver_comap q (C'.rescale u))
    rw [← pullback.condition] at h
    exact h.comap_of_comp
  -- `w₁ = x^t`.
  have ha := C'.one_add_shift_pos u
  have hb := C.one_add_shift_pos (CubeFrame.restrictLink hq u)
  have ht : 0 < (1 / (1 + C.shift (CubeFrame.restrictLink hq u))) / (1 / (1 + C'.shift u)) := by
    positivity
  have e : ((C'.rescale u).comap q).rpowPos _ ht = C.rescale (CubeFrame.restrictLink hq u) :=
    BethPoint.rpowPos_comap_rpow q u.toBethPoint _ _ _ _ ht
  have hxw := hx.rpowPos ht
  rw [e] at hxw
  obtain rfl := BethPoint.eq_of_liesOver_of_isNormalizedBlowup C.frame.isIntegrallyClosed hIadm hf
    (w := C.rescaleLink ⟨_, hu'⟩) hw₁ hxw
  -- `|Tc(J)|_x ≤ |J|_x`.
  set K : Ideal (Y.presheaf.stalk (g y')) := pullbackIdealAt f J (g y')
  have hle' : seminormIdeal x.seminorm (taylorCoeffIdeal τ₁ K) ≤ seminormIdeal x.seminorm K := by
    have e₁ : seminormIdeal (x.rpowPos _ ht).seminorm (taylorCoeffIdeal τ₁ K) =
        seminormIdeal x.seminorm (taylorCoeffIdeal τ₁ K) ^ (_ : ℝ) :=
      seminormIdeal_eq_rpow (v := x.seminorm) (v' := (x.rpowPos _ ht).seminorm)
        (I := taylorCoeffIdeal τ₁ K) x.le_one ht (fun _ => rfl) (IsNoetherian.noetherian _)
    have e₂ : seminormIdeal (x.rpowPos _ ht).seminorm K = seminormIdeal x.seminorm K ^ (_ : ℝ) :=
      seminormIdeal_eq_rpow (v := x.seminorm) (v' := (x.rpowPos _ ht).seminorm) (I := K)
        x.le_one ht (fun _ => rfl) (IsNoetherian.noetherian _)
    refine (Real.rpow_le_rpow_iff (seminormIdeal_nonneg _) (seminormIdeal_nonneg _) ht).1 ?_
    rw [← e₁, ← e₂]
    exact hle
  -- The log chart at `y'`.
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
  obtain ⟨C₂⟩ : IsLogRegular _ (pullbackIdealAt f' C'.cubeBoundary y') :=
    isLogRegular_stalk_of_isPullback hsq y' (ZMod p) C₁ _ (congrArg Ideal.radical hbd)
  -- The log Taylor map at `y'`.
  obtain ⟨n₂, b₂, hb₂⟩ := exists_isAbsolutePBasis_lift k hk (f' ≫ C'.frame.toBase) y'
  have hL₂ := hasLogLifting_comap k hk (f' ≫ C'.frame.toBase) (fun y => (hf'.isNormal y).1) f'
    C'.cubeBoundary y' C₂ b₂ hb₂
  obtain ⟨τ₂, hτ₂, -⟩ := C₂.existsUnique_isLogTaylorMap hL₂
    (natCast_eq_zero_stalk k (f' ≫ C'.frame.toBase) y')
  refine ⟨pullback f q, f', hf', v.toBethPoint, hvu, C₂, n₂, b₂, hb₂, τ₂, hτ₂, ?_⟩
  -- Lemma 9.3.6 along `φ`.
  have hJy : pullbackIdealAt f' (J.comap q) y' = K.map φ := by
    rw [pullbackIdealAt, stalkIdeal_comap, ← pullbackIdealAt_comp, ← pullback.condition,
      pullbackIdealAt_comp]
  have hφ (m) (hm : pullbackIdealAt f C.cubeBoundary (g y') ≤ (Ideal.span {m}).radical) :
      pullbackIdealAt f' C'.cubeBoundary y' ≤ (Ideal.span {φ m}).radical := by
    calc pullbackIdealAt f' C'.cubeBoundary y'
        ≤ (pullbackIdealAt f C.cubeBoundary (g y')).map φ := by
          rw [hbd]
          exact Ideal.mul_le_inf.trans inf_le_left
      _ ≤ (Ideal.span {m}).radical.map φ := Ideal.map_mono hm
      _ ≤ ((Ideal.span {m}).map φ).radical := Ideal.map_radical_le _
      _ = (Ideal.span {φ m}).radical := by rw [Ideal.map_span, Set.image_singleton]
  rw [hJy]
  calc seminormIdeal v.seminorm (taylorCoeffIdeal τ₂ (K.map φ))
      ≤ seminormIdeal v.seminorm ((taylorCoeffIdeal τ₁ K).map φ) :=
        seminormIdeal_taylorCoeffIdeal_map_le_of_finiteType k hk (f ≫ C.frame.toBase) hf.isNormal f
          C.cubeBoundary (g y') C₁ b₁ hb₁ hτ₁ hτ₂ φ hφ K v.le_one
    _ = seminormIdeal x.seminorm (taylorCoeffIdeal τ₁ K) :=
        seminormIdeal_map_eq v.le_one (fun _ => rfl) _
    _ ≤ seminormIdeal x.seminorm K := hle'
    _ = seminormIdeal v.seminorm (K.map φ) := (seminormIdeal_map_eq v.le_one (fun _ => rfl) _).symm

/-- (V5) of Definition 10.1.2 for the patching system `G(A)` of Definition 11.3.1, for every link frame `A` over an F-finite field `k` of characteristic `p` and every choice of Gauss points `G`, with no open hypothesis: if a stable ideal `I` of `X_S` sees `f ∈ Φ_S` at `p_{ST}(z)`, then `I 𝒪_{X_T}` sees `p_{ST}^* f` at `z`. This is part (a) of Statement P of Volume 10 of the handbook: `frameVis_res` derives (V5) from the base change of control between cube frames `CubeControlBaseChange`, and `cubeControlBaseChange` proves that over an F-finite field. So the field `vis_res` of `LinkFrame.framePatchingSystemOf G hk (cubeControlBaseChange hk A)`, and so of `LinkFrame.frameSystemOf G hk (cubeControlBaseChange hk A)`, rests on no named hypothesis. -/
theorem frameVis_res_of_isFFiniteField [Fact p.Prime] [CharP k p] (hk : IsFFiniteField k p)
    {A : LinkFrame.{u} k} (G : ∀ S, GaussPointOnLink p (A.cubeFrame S).cubeBoundary)
    {S T : Finset Patching.Var} (h : S ⊆ T) (s : A.FrameModel S) {f : A.frameCube S → ℝ}
    (hf : f ∈ A.frameLogFns S) :
    A.frameProj h ⁻¹' frameVis G s f ⊆
      frameVis G (A.frameRes h s) (fun z => f (A.frameProj h z)) :=
  frameVis_res G (cubeControlBaseChange hk A) h s hf

end LinkFrame

end Singularity
