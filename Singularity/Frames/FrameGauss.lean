/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.GaussLink
import Singularity.Control.Step
import Singularity.Frames.FrameCoords

/-!
# The Gauss point on a cube frame

This file builds the point of `L_S` through which Section 11.3 of Volume 10 of the handbook reads control on a cube frame `A_S` of a link frame `A`. Control on `A_S` is measured at the rescaled point `ẑ`, with `|f|_ẑ = |f|_z^(1/(1 + c(z)))` and `c(z) = -∑_{v ∈ S} log |t_v|_z`, for the boundary `π_S = π ∏_{v ∈ S} t_v`. For `z ∈ L_S` the point `ẑ` lies on the link `L(X_S, π_S)`, since `|π_S|_z = e^(-1) e^(-c(z))`. If `I` is good at `z`, the Gauss point `η = η_I(ẑ)` of Section 9.2 is a point of `L(X_S, π_S)`, and `η̃ = η^(1 + c(z))` is a point of `L_S`: `η` keeps the values of the boundary sections `t_v` and `∏ t_v`, so `|t_v|_η̃ = |t_v|_z` and `|π|_η̃ = e^(-1)`.

The facts about the Gauss point are the structure `GaussPointOnLink` for `(X_S, π_S)`. The coordinates `t_v` are not zero, so `π_S` is invertible, and `GaussPointOnLink.ofFiniteType` constructs the structure over an F-finite field (`gaussPointOnLink`). From it, `|J|_z ≤ |J|_η̃` for every ideal sheaf `J`, and `I ▷_z J` on the cube if and only if `|J|_η̃ = |J|_z`, for every admissible `J` (Proposition 9.2.4).

## Main definitions

* `BethPoint.rpowPos w s`: the point `|·|_w^s` of `X^beth` for any `s > 0`.
* `LinkFrame.CubeFrame.rescaleLink`: the point `ẑ` of `L(X_S, π_S)` for `z ∈ L_S`.
* `LinkFrame.CubeFrame.gaussPointOnLink`: the Gauss point on the link of `(X_S, π_S)` over an F-finite field.
* `LinkFrame.CubeFrame.gaussPoint`: the point `η̃ = η_I(ẑ)^(1 + c(z))` of the link of `A_S`.

## Main results

* `BethPoint.idealNorm_rpow`, `BethPoint.idealNorm_rpowPos`: `|J|_(w^s) = |J|_w^s` on a locally Noetherian scheme.
* `LinkFrame.CubeFrame.coord_ne_zero`, `LinkFrame.CubeFrame.cubeBoundary_invertible`: `t_v ≠ 0`, and `π_S` is invertible.
* `LinkFrame.CubeFrame.gaussPoint_mem_cubeLink`: `η̃ ∈ L_S`, from `coordNorm_gaussBeth`.
* `LinkFrame.CubeFrame.idealNorm_le_gaussBeth`: `|J|_z ≤ |J|_η̃`.
* `LinkFrame.CubeFrame.controlsAt_iff_gaussBeth`: `I ▷_z J` if and only if `|J|_η̃ = |J|_z`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry

universe u

namespace Singularity

/-- For `v ≤ 1` and a finitely generated ideal `I`, the norm of `I` for `f ↦ v(f)^s` is `|I|_v^s`. -/
theorem seminormIdeal_eq_rpow {R : Type*} [CommRing R] {v v' : MulRingSeminorm R}
    (hv : ∀ f, v f ≤ 1) {s : ℝ} (hs : 0 < s) (h : ∀ f, v' f = v f ^ s) {I : Ideal R}
    (hI : I.FG) : seminormIdeal v' I = seminormIdeal v I ^ s := by
  have hv' : ∀ f, v' f ≤ 1 := fun f => by
    rw [h]
    exact Real.rpow_le_one (apply_nonneg _ _) (hv f) hs.le
  obtain ⟨g, hg, hgI⟩ := exists_seminormIdeal_eq v hv hI
  refine le_antisymm (seminormIdeal_le fun f hf => ?_) ?_
  · rw [h]
    exact Real.rpow_le_rpow (apply_nonneg _ _) (le_seminormIdeal hv hf) hs.le
  · rw [hgI, ← h]
    exact le_seminormIdeal hv' hg

/-- The ideal sheaf of an ideal of global sections is monotone in the ideal. -/
theorem _root_.AlgebraicGeometry.Scheme.IdealSheafData.ofIdealTop_mono {X : Scheme.{u}}
    {I J : Ideal Γ(X, ⊤)} (h : I ≤ J) :
    Scheme.IdealSheafData.ofIdealTop I ≤ Scheme.IdealSheafData.ofIdealTop J := fun U => by
  rw [Scheme.IdealSheafData.ofIdealTop_ideal, Scheme.IdealSheafData.ofIdealTop_ideal]
  exact Ideal.map_mono h

namespace BethPoint

variable {X : Scheme.{u}}

/-- The point `w^s` of `X^beth` for any `s > 0`: the same centre, with the seminorm `f ↦ |f|_w^s`. It is subadditive because `|·|_w` is nonarchimedean. For `s ≤ 1` it is `w.rpow s`. -/
noncomputable def rpowPos (w : BethPoint X) (s : ℝ) (hs : 0 < s) : BethPoint X where
  centre := w.centre
  seminorm :=
    { toFun := fun f => w.seminorm f ^ s
      map_zero' := by simp [Real.zero_rpow hs.ne']
      add_le' := fun f g => by
        refine (Real.rpow_le_rpow (apply_nonneg _ _) (seminorm_add_le_max w.seminorm w.le_one f g)
          hs.le).trans ?_
        have ha := Real.rpow_nonneg (apply_nonneg w.seminorm f) s
        have hb := Real.rpow_nonneg (apply_nonneg w.seminorm g) s
        rcases le_total (w.seminorm f) (w.seminorm g) with h | h
        · rw [max_eq_right h]
          linarith
        · rw [max_eq_left h]
          linarith
      neg' := fun f => by simp
      map_one' := by simp
      map_mul' := fun f g => by
        simp only [map_mul]
        exact Real.mul_rpow (apply_nonneg _ _) (apply_nonneg _ _) }
  le_one f := Real.rpow_le_one (apply_nonneg _ _) (w.le_one f) hs.le
  lt_one f hf := Real.rpow_lt_one (apply_nonneg _ _) (w.lt_one f hf) hs

variable [IsLocallyNoetherian X]

/-- `|J|_(w^s) = |J|_w^s` for `0 < s ≤ 1`. -/
theorem idealNorm_rpow (w : BethPoint X) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (J : X.IdealSheafData) : (w.rpow s hs hs1).idealNorm J = w.idealNorm J ^ s :=
  seminormIdeal_eq_rpow w.le_one hs (fun _ => rfl) (IsNoetherian.noetherian _)

/-- `|J|_(w^s) = |J|_w^s` for `s > 0`. -/
theorem idealNorm_rpowPos (w : BethPoint X) {s : ℝ} (hs : 0 < s) (J : X.IdealSheafData) :
    (w.rpowPos s hs).idealNorm J = w.idealNorm J ^ s :=
  seminormIdeal_eq_rpow w.le_one hs (fun _ => rfl) (IsNoetherian.noetherian _)

end BethPoint

/-- The norm of the ideal sheaf `(f)` of a global section `f` is the value of the germ of `f`. -/
theorem BethPoint.idealNorm_ofIdealTop_span {X : Scheme.{u}} (w : BethPoint X) (f : Γ(X, ⊤)) :
    w.idealNorm (Scheme.IdealSheafData.ofIdealTop (Ideal.span {f})) =
      w.seminorm (X.presheaf.germ ⊤ w.centre trivial f) := by
  rw [BethPoint.idealNorm, BethPoint.norm, stalkIdeal_ofIdealTop_span_singleton,
    seminormIdeal_span_singleton w.le_one]

namespace LinkFrame

namespace CubeFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} {S : Finset Patching.Var}
  (C : A.CubeFrame S)

/-- On `L_S`, `∏_{v ∈ S} |t_v|_z = e^(-c(z))`. -/
theorem prod_coordNorm {z : C.frame.Link} (hz : z ∈ C.cubeLink) :
    ∏ v, C.coordNorm v z = Real.exp (-C.shift z) := by
  rw [shift, neg_neg, Real.exp_sum]
  refine Finset.prod_congr rfl fun v _ => (Real.exp_log ?_).symm
  exact (Real.exp_pos _).trans_le (hz v)

/-- The norm of `∏_{v ∈ S} t_v` at a point of the link of `A_S` is `∏_{v ∈ S} |t_v|_z`. -/
theorem idealNorm_prod_coord (w : BethPoint C.frame.X) :
    w.idealNorm (Scheme.IdealSheafData.ofIdealTop (Ideal.span {∏ v, C.coord v})) =
      ∏ v, w.seminorm (C.frame.X.presheaf.germ ⊤ w.centre trivial (C.coord v)) := by
  rw [BethPoint.idealNorm_ofIdealTop_span, map_prod, map_prod]

/-- On `L_S`, `|∏_{v ∈ S} t_v|_z = e^(-c(z))`. -/
theorem idealNorm_prod_coord_of_mem {z : C.frame.Link} (hz : z ∈ C.cubeLink) :
    z.idealNorm (Scheme.IdealSheafData.ofIdealTop (Ideal.span {∏ v, C.coord v})) =
      Real.exp (-C.shift z) := by
  rw [idealNorm_prod_coord]
  exact C.prod_coordNorm hz

/-- On `L_S`, `|π_S|_z = e^(-1) e^(-c(z))`. -/
theorem idealNorm_cubeBoundary {z : C.frame.Link} (hz : z ∈ C.cubeLink) :
    z.idealNorm C.cubeBoundary = Real.exp (-1) * Real.exp (-C.shift z) := by
  rw [cubeBoundary, BethPoint.idealNorm_mul, z.idealNorm_boundary, C.idealNorm_prod_coord_of_mem hz]

/-- An ideal sheaf whose support lies in the support of `π` is admissible for `π_S`. -/
theorem isAdmissible_cubeBoundary {J : C.frame.X.IdealSheafData}
    (hJ : (J.support : Set C.frame.X) ⊆ C.frame.boundary.support) :
    IsAdmissible C.cubeBoundary J := by
  refine hJ.trans ?_
  rw [cubeBoundary, Scheme.IdealSheafData.support_mul]
  exact Set.subset_union_left

/-- A stable ideal of `A_S` is admissible for `π_S`. -/
theorem isAdmissible_cubeBoundary_of_isStable {J : C.frame.X.IdealSheafData}
    (hJ : C.frame.IsStable J) : IsAdmissible C.cubeBoundary J :=
  C.isAdmissible_cubeBoundary hJ.2.1

/-- `(∏_{v ∈ S} t_v)` is admissible for `π_S`. -/
theorem isAdmissible_prod_coord :
    IsAdmissible C.cubeBoundary
      (Scheme.IdealSheafData.ofIdealTop (Ideal.span {∏ v, C.coord v})) := by
  rw [IsAdmissible, cubeBoundary, Scheme.IdealSheafData.support_mul]
  exact Set.subset_union_right

/-- `(t_v)` is admissible for `π_S`, since `t_v` divides `∏_{u ∈ S} t_u`. -/
theorem isAdmissible_coord (v : S) :
    IsAdmissible C.cubeBoundary
      (Scheme.IdealSheafData.ofIdealTop (Ideal.span {C.coord v})) :=
  (Scheme.IdealSheafData.support_antitone (Scheme.IdealSheafData.ofIdealTop_mono
    (Ideal.span_singleton_le_span_singleton.2 (Finset.dvd_prod_of_mem _ (Finset.mem_univ v))))).trans
    C.isAdmissible_prod_coord

/-- `1 + c(z) > 0`. -/
theorem one_add_shift_pos (z : C.frame.Link) : 0 < 1 + C.shift z := by
  linarith [C.shift_nonneg z]

/-- `|J|_ẑ = |J|_z^(1/(1 + c(z)))`. -/
theorem idealNorm_rescale (z : C.frame.Link) (J : C.frame.X.IdealSheafData) :
    (C.rescale z).idealNorm J = z.idealNorm J ^ (1 / (1 + C.shift z)) :=
  z.toBethPoint.idealNorm_rpow _ _ J

/-- The rescaled point `ẑ` of a point `z ∈ L_S` lies on the link `L(X_S, π_S)` (Section 11.3). -/
noncomputable def rescaleLink (z : C.cubeLink) : LinkPoint C.frame.X C.cubeBoundary where
  toBethPoint := C.rescale z.1
  idealNorm_boundary := by
    rw [idealNorm_rescale, C.idealNorm_cubeBoundary z.2, ← Real.exp_add, ← Real.exp_mul]
    have := C.one_add_shift_pos z.1
    congr 1
    field_simp
    ring

/-- The point `ẑ` of `L(X_S, π_S)` is the rescaled point of `z`. -/
@[simp]
theorem rescaleLink_toBethPoint (z : C.cubeLink) : (C.rescaleLink z).toBethPoint = C.rescale z.1 :=
  rfl

/-- The coordinate `t_v` of `A_S` is not zero: the translation `t_v ↦ t_v + T` of the chain moves it. -/
theorem coord_ne_zero (v : S) : C.coord v ≠ 0 := by
  intro h
  have h' := C.translation_coord v v
  simp [h] at h'
  exact PowerSeries.X_ne_zero h'.symm

/-- The germ of the coordinate `t_v` at a point of `X_S` is not zero. -/
theorem germ_coord_ne_zero (v : S) (z : C.frame.X) :
    C.frame.X.presheaf.germ ⊤ z trivial (C.coord v) ≠ 0 := fun h =>
  C.coord_ne_zero v (germ_injective_of_isIntegral _ (U := ⊤) z trivial (h.trans (map_zero _).symm))

/-- The boundary `π_S = π ∏_{v ∈ S} t_v` of `A_S` is invertible: its stalks are generated by a nonzerodivisor. -/
theorem cubeBoundary_invertible (z : C.frame.X) :
    ∃ a ∈ nonZeroDivisors (C.frame.X.presheaf.stalk z), stalkIdeal C.cubeBoundary z = Ideal.span {a} := by
  obtain ⟨a, ha, hab⟩ := C.frame.boundary_invertible z
  refine ⟨a * C.frame.X.presheaf.germ ⊤ z trivial (∏ v, C.coord v),
    mul_mem ha (mem_nonZeroDivisors_of_ne_zero ?_), ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun v _ => C.germ_coord_ne_zero v z
  · rw [cubeBoundary, stalkIdeal_mul, hab, stalkIdeal_ofIdealTop_span_singleton,
      Ideal.span_singleton_mul_span_singleton]

/-- The Gauss point on the link of `(X_S, π_S)` (Section 9.2), from `GaussPointOnLink.ofFiniteType`: `X_S` is an integral normal variety over `k` and `π_S` is invertible. -/
noncomputable def gaussPointOnLink {p : ℕ} [Fact p.Prime] [CharP k p] (hk : IsFFiniteField k p) :
    GaussPointOnLink p C.cubeBoundary :=
  have : LocallyOfFiniteType C.frame.toBase := IsVariety.finiteType
  have : QuasiCompact C.frame.toBase := IsVariety.quasiCompact
  .ofFiniteType C.frame.isIntegrallyClosed k hk C.frame.toBase C.cubeBoundary_invertible

variable {p : ℕ} (G : GaussPointOnLink p C.cubeBoundary)

/-- The Gauss point `η = η_I(ẑ)`, a point of `L(X_S, π_S)`, for an ideal `I` that is admissible for `π_S` and good at `z ∈ L_S` on the cube. -/
noncomputable def gaussLink {I : C.frame.X.IdealSheafData} (hI : IsAdmissible C.cubeBoundary I)
    (z : C.cubeLink) (hz : C.IsGoodAt p I z.1) : LinkPoint C.frame.X C.cubeBoundary :=
  G.point I (C.rescaleLink z) hI hz

/-- The point `η̃ = η_I(ẑ)^(1 + c(z))` of `X_S^beth` (Section 11.3). -/
noncomputable def gaussBeth {I : C.frame.X.IdealSheafData} (hI : IsAdmissible C.cubeBoundary I)
    (z : C.cubeLink) (hz : C.IsGoodAt p I z.1) : BethPoint C.frame.X :=
  (C.gaussLink G hI z hz).toBethPoint.rpowPos (1 + C.shift z.1) (C.one_add_shift_pos z.1)

variable {I : C.frame.X.IdealSheafData} (hI : IsAdmissible C.cubeBoundary I) (z : C.cubeLink)
  (hz : C.IsGoodAt p I z.1)

/-- `|J|_η̃ = |J|_η^(1 + c(z))`. -/
theorem idealNorm_gaussBeth (J : C.frame.X.IdealSheafData) :
    (C.gaussBeth G hI z hz).idealNorm J =
      (C.gaussLink G hI z hz).idealNorm J ^ (1 + C.shift z.1) :=
  BethPoint.idealNorm_rpowPos _ _ J

/-- `(|J|_z^(1/(1 + c)))^(1 + c) = |J|_z`. -/
theorem idealNorm_rescale_rpow (J : C.frame.X.IdealSheafData) :
    (C.rescale z.1).idealNorm J ^ (1 + C.shift z.1) = z.1.idealNorm J := by
  rw [idealNorm_rescale, one_div]
  exact Real.rpow_inv_rpow (BethPoint.idealNorm_nonneg _ J) (C.one_add_shift_pos z.1).ne'

/-- `η̃` keeps the values of the boundary sections of `π_S`. -/
theorem idealNorm_gaussBeth_of_boundarySection (m : Γ(C.frame.X, ⊤))
    (hm : IsAdmissible C.cubeBoundary (Scheme.IdealSheafData.ofIdealTop (Ideal.span {m}))) :
    (C.gaussBeth G hI z hz).idealNorm (Scheme.IdealSheafData.ofIdealTop (Ideal.span {m})) =
      z.1.idealNorm (Scheme.IdealSheafData.ofIdealTop (Ideal.span {m})) := by
  rw [idealNorm_gaussBeth, gaussLink, G.idealNorm_boundarySection I (C.rescaleLink z) hI hz m hm]
  exact C.idealNorm_rescale_rpow z _

/-- `|J|_z ≤ |J|_η̃` for every ideal sheaf `J` (Proposition 9.2.2(4)). -/
theorem idealNorm_le_gaussBeth (J : C.frame.X.IdealSheafData) :
    z.1.idealNorm J ≤ (C.gaussBeth G hI z hz).idealNorm J := by
  rw [idealNorm_gaussBeth, ← C.idealNorm_rescale_rpow z J]
  exact Real.rpow_le_rpow (BethPoint.idealNorm_nonneg _ J) (G.idealNorm_le I (C.rescaleLink z) hI hz J)
    (C.one_add_shift_pos z.1).le

/-- `I ▷_z J` on the cube if and only if `|J|_η̃ = |J|_z`, for `J` admissible for `π_S` (Proposition 9.2.4). -/
theorem controlsAt_iff_gaussBeth {J : C.frame.X.IdealSheafData}
    (hJ : IsAdmissible C.cubeBoundary J) :
    C.ControlsAt p I J z.1 ↔ (C.gaussBeth G hI z hz).idealNorm J = z.1.idealNorm J := by
  rw [idealNorm_gaussBeth, ← C.idealNorm_rescale_rpow z J,
    Real.rpow_left_inj (BethPoint.idealNorm_nonneg _ J) (BethPoint.idealNorm_nonneg _ J)
      (C.one_add_shift_pos z.1).ne']
  exact G.controlsAt_iff I (C.rescaleLink z) hI hz J hJ

/-- `|t_v|_η̃ = |t_v|_z`. -/
theorem coordNorm_gaussBeth (v : S) :
    (C.gaussBeth G hI z hz).seminorm
        (C.frame.X.presheaf.germ ⊤ (C.gaussBeth G hI z hz).centre trivial (C.coord v)) =
      C.coordNorm v z.1 := by
  rw [← BethPoint.idealNorm_ofIdealTop_span,
    C.idealNorm_gaussBeth_of_boundarySection G hI z hz _ (C.isAdmissible_coord v),
    BethPoint.idealNorm_ofIdealTop_span]
  rfl

/-- `|π|_η̃ = e^(-1)`: `|π_S|_η = e^(-1)` and `η` keeps the value `e^(-c(z)/(1 + c(z)))` of `∏_{v ∈ S} t_v`. -/
theorem idealNorm_boundary_gaussBeth :
    (C.gaussBeth G hI z hz).idealNorm C.frame.boundary = Real.exp (-1) := by
  have hc := C.one_add_shift_pos z.1
  have hπ : (C.gaussLink G hI z hz).idealNorm (C.frame.boundary *
      Scheme.IdealSheafData.ofIdealTop (Ideal.span {∏ v, C.coord v})) = Real.exp (-1) :=
    (C.gaussLink G hI z hz).idealNorm_boundary
  rw [BethPoint.idealNorm_mul, gaussLink,
    G.idealNorm_boundarySection I (C.rescaleLink z) hI hz _ C.isAdmissible_prod_coord,
    ← gaussLink, rescaleLink_toBethPoint, idealNorm_rescale, C.idealNorm_prod_coord_of_mem z.2,
    ← Real.exp_mul] at hπ
  rw [idealNorm_gaussBeth, eq_div_of_mul_eq (Real.exp_pos _).ne' hπ, ← Real.exp_sub,
    ← Real.exp_mul]
  congr 1
  field_simp
  ring

/-- `η̃` is a point of the link of `A_S`. -/
noncomputable def gaussPoint : C.frame.Link where
  toBethPoint := C.gaussBeth G hI z hz
  idealNorm_boundary := C.idealNorm_boundary_gaussBeth G hI z hz

/-- `η̃ ∈ L_S`. -/
theorem gaussPoint_mem_cubeLink : C.gaussPoint G hI z hz ∈ C.cubeLink := fun v =>
  (z.2 v).trans_eq (C.coordNorm_gaussBeth G hI z hz v).symm

end CubeFrame

end LinkFrame

end Singularity
