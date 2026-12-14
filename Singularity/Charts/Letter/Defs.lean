/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.MoveOverK

/-!
# Points over `k` and their classes

The letters of the stable chart proof act on `k`-points of a subfield `K` of `Ω = κ((t^ℝ))`. This
file sets up that vocabulary on top of the point classes of `Charts.PointClass`, without a second
copy of them.

A `k`-embedding `P : K → Ω` is a point (`Letter.IsPt`) when it keeps the absolute value. The
points of `K` form the set `Letter.pointsOver K`. Each point is a point of `Charts.IsoPoint K`,
so it has a class in `Charts.PointClass K` and a graded class in `Charts.GradedClass K`. The
classes that come from points over `k` form `Letter.PointClassOver K` and
`Letter.GradedEmbedding K`.

The `k`-automorphisms of `Ω` that keep the absolute value form `Letter.isometricAut k κ`. Each of
them is an element of `Charts.isometryGroup`, so the actions of that group on classes restrict to
actions of `isometricAut k κ` on `PointClassOver K` and on `GradedEmbedding K`. The graded
trivial ones form `Letter.grTrivialAut k κ`.

## Main definitions

* `Letter.IsPt`, `Letter.SameGraded`, `Letter.IsTranslate`, `Letter.ClosedDiscShiftsSameGraded`.
* `Letter.pointsOver`, `Letter.PointClassOver`, `Letter.mkPointClassOver`,
  `Letter.GradedEmbedding`, `Letter.mkGradedEmbedding`, `Letter.residueFieldImage`.
* `Letter.isometricAut`, `Letter.grTrivialAut`, with the two actions.

## Main results

* `Letter.exists_eq_mkPointClassOver`: every class over `k` is the class of a point.
* `Letter.comp_mem_pointsOver`: an automorphism in `isometricAut k κ` keeps points.
* `Letter.smul_mkPointClassOver`: the action on classes is composition on points.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts.Letter

noncomputable section

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

variable {K : IntermediateField k (HahnSeries ℝ κ)}

/-! ### Points, nearness of leading terms and translates -/

/-- A point of `K` over `k`: a `k`-embedding `P : K → Ω` with `|P f| = |f|` for all `f`. -/
def IsPt (P : K →ₐ[k] Ω) : Prop :=
  IsIsometricEmbedding (P : K →+* Ω)

/-- `Q` has the leading terms of `P`: `|Q f - P f| < |P f|` for every non-zero `f ∈ K`. -/
def SameGraded (P Q : K →ₐ[k] Ω) : Prop :=
  HasSameLeadingTerms K (P : K →+* Ω) (Q : K →+* Ω)

/-- `Q` is the translate of `P` by `b` along the coordinate `y_j` of the chart `C`: `Q` stays
within distance `1` of `P` on the ring of `C`, adds `b` to `y_j`, and agrees with `P` on every
other coordinate of `C`. -/
def IsTranslate (C : Chart k κ) (j : Fin C.c) (P : K →ₐ[k] Ω) (b : Ω) (Q : K →ₐ[k] Ω) :
    Prop :=
  (∀ f : K, (f : Ω) ∈ C.ring → absVal (Q f - P f) < 1) ∧
    ∀ (l : C.Idx) (f : K), (f : Ω) = C.coord l →
      Q f = P f + if l = Sum.inr (Sum.inl j) then b else 0

variable (K) in
/-- Every shift of size at most `r` along `y_j` can be made: for each point `P` and each `b`
with `|b| ≤ r`, some translate of `P` by `b` along `y_j` has the leading terms of `P`. -/
def ClosedDiscShiftsSameGraded (C : Chart k κ) (j : Fin C.c) (r : ℝ≥0) : Prop :=
  ∀ (P : K →ₐ[k] Ω) (b : Ω), IsPt P → absVal b ≤ r →
    ∃ Q, IsTranslate C j P b Q ∧ SameGraded P Q

variable (K) in
/-- The points of `K` over `k`. -/
def pointsOver : Set (K →ₐ[k] Ω) :=
  {P | IsPt P}

theorem mem_pointsOver {P : K →ₐ[k] Ω} : P ∈ pointsOver K ↔ IsPt P :=
  Iff.rfl

/-- A point over `k`, seen as a point of `Charts.IsoPoint K`. -/
def toIsoPoint (P : pointsOver K) : IsoPoint K :=
  ⟨(P.1 : K →+* Ω), P.2⟩

/-- The residues of the values of `Q` of absolute value at most `1`. -/
def residueFieldImage (Q : K →ₐ[k] Ω) : Set κ :=
  {c | ∃ f : K, absVal (Q f) ≤ 1 ∧ residue (Q f) = c}

/-! ### Classes of points over `k` -/

variable (K) in
/-- The point classes of `K` that contain a point over `k`. -/
def PointClassOver :=
  {y : PointClass K // ∃ P : pointsOver K, (toIsoPoint P).cls = y}

variable (K) in
/-- The graded classes of `K` that contain a point over `k`. -/
def GradedEmbedding :=
  {x : GradedClass K // ∃ P : pointsOver K, (toIsoPoint P).gcls = x}

/-- The class of a point over `k`. -/
def mkPointClassOver (P : pointsOver K) : PointClassOver K :=
  ⟨(toIsoPoint P).cls, P, rfl⟩

/-- The graded class of a point over `k`. -/
def mkGradedEmbedding (P : pointsOver K) : GradedEmbedding K :=
  ⟨(toIsoPoint P).gcls, P, rfl⟩

theorem exists_eq_mkPointClassOver (y : PointClassOver K) :
    ∃ P : pointsOver K, mkPointClassOver P = y :=
  let ⟨P, hP⟩ := y.2
  ⟨P, Subtype.ext hP⟩

theorem exists_eq_mkGradedEmbedding (x : GradedEmbedding K) :
    ∃ P : pointsOver K, mkGradedEmbedding P = x :=
  let ⟨P, hP⟩ := x.2
  ⟨P, Subtype.ext hP⟩

theorem mkPointClassOver_eq_iff {P Q : pointsOver K} :
    mkPointClassOver P = mkPointClassOver Q ↔ IsNear K (P.1 : K →+* Ω) (Q.1 : K →+* Ω) :=
  Subtype.ext_iff.trans IsoPoint.cls_eq_cls

/-! ### Automorphisms over `k` -/

variable (k κ) in
/-- A `k`-automorphism of `Ω` as a ring automorphism. -/
def algAutToRingAut : (Ω ≃ₐ[k] Ω) →* (Ω ≃+* Ω) where
  toFun g := g.toRingEquiv
  map_one' := rfl
  map_mul' _ _ := rfl

variable (k κ) in
/-- The `k`-automorphisms of `Ω` that keep the absolute value. -/
def isometricAut : Subgroup (Ω ≃ₐ[k] Ω) :=
  isometryGroup.comap (algAutToRingAut k κ)

variable (k κ) in
/-- The `k`-automorphisms `g` of `Ω` with `|g f - f| < |f|` for every non-zero `f`. -/
def grTrivialAut : Subgroup (Ω ≃ₐ[k] Ω) :=
  gradedTrivial.comap (algAutToRingAut k κ)

theorem mem_isometricAut {g : Ω ≃ₐ[k] Ω} : g ∈ isometricAut k κ ↔ IsIsometric g.toRingEquiv :=
  Iff.rfl

theorem grTrivialAut_le_isometricAut : grTrivialAut k κ ≤ isometricAut k κ :=
  Subgroup.comap_mono gradedTrivial_le_isometryGroup

/-- An automorphism in `isometricAut k κ` as an element of `Charts.isometryGroup`. -/
def isometricAut.toIso : isometricAut k κ →* isometryGroup (κ := κ) :=
  (algAutToRingAut k κ).subgroupComap _

theorem comp_mem_pointsOver (g : isometricAut k κ) {P : K →ₐ[k] Ω} (hP : P ∈ pointsOver K) :
    ((g : Ω ≃ₐ[k] Ω) : Ω →ₐ[k] Ω).comp P ∈ pointsOver K :=
  fun f => (g.2 (P f)).trans (hP f)

/-- An automorphism in `isometricAut k κ` composed with a point over `k`. -/
def smulPt (g : isometricAut k κ) (P : pointsOver K) : pointsOver K :=
  ⟨_, comp_mem_pointsOver g P.2⟩

theorem toIsoPoint_smulPt (g : isometricAut k κ) (P : pointsOver K) :
    toIsoPoint (smulPt g P) = isometricAut.toIso g • toIsoPoint P :=
  rfl

instance instMulActionPointClassOver : MulAction (isometricAut k κ) (PointClassOver K) where
  smul g y := ⟨isometricAut.toIso g • y.1, by
    obtain ⟨P, hP⟩ := y.2
    exact ⟨smulPt g P, by rw [← hP]; rfl⟩⟩
  one_smul y := Subtype.ext (by
    change isometricAut.toIso 1 • y.1 = y.1
    rw [map_one, one_smul])
  mul_smul g h y := Subtype.ext (by
    change isometricAut.toIso (g * h) • y.1 = isometricAut.toIso g • isometricAut.toIso h • y.1
    rw [map_mul, mul_smul])

instance instMulActionGradedEmbedding : MulAction (isometricAut k κ) (GradedEmbedding K) where
  smul g x := ⟨isometricAut.toIso g • x.1, by
    obtain ⟨P, hP⟩ := x.2
    exact ⟨smulPt g P, by rw [← hP]; rfl⟩⟩
  one_smul x := Subtype.ext (by
    change isometricAut.toIso 1 • x.1 = x.1
    rw [map_one, one_smul])
  mul_smul g h x := Subtype.ext (by
    change isometricAut.toIso (g * h) • x.1 = isometricAut.toIso g • isometricAut.toIso h • x.1
    rw [map_mul, mul_smul])

theorem smul_mkPointClassOver (g : isometricAut k κ) (P : pointsOver K) :
    g • mkPointClassOver P = mkPointClassOver (smulPt g P) :=
  rfl

theorem smul_mkGradedEmbedding (g : isometricAut k κ) (P : pointsOver K) :
    g • mkGradedEmbedding P = mkGradedEmbedding (smulPt g P) :=
  rfl

end

end Singularity.Charts.Letter
