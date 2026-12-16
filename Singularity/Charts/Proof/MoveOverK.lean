/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Large
import Singularity.Charts.Proof.MoveGraded
import Singularity.Charts.Proof.MoveLift

/-!
# Points residually over `k`

Item Θ2e-5a of route Θ (issue #1435): the group, the classes, the graded data and the defining
field of the move system of a subfield `L` of `Ω = κ((t^ℝ))`.

A point `P` of `L` is residually over `k` when `residue (P c) = c` for `c ∈ k`. The isometries
whose residue map fixes `k` form the group `kIso k κ`; they keep the points residually over `k`,
and so act on their classes `KClass L` and on their graded classes `KGraded L` (points modulo
the same leading terms). The defining field of a graded class is the residue field of a
representative, which contains `k` and depends only on the leading terms.

When `Ω` is large over `k` and `trdeg_k L ≤ ℵ₀`, the classes `KClass L` form a single orbit
(`Charts.KClass.exists_smul_eq`): extend two points `P` and `Q` to isometric automorphisms
`g_P` and `g_Q`; then `g_Q g_P⁻¹` maps `P` to `Q`, and its residue map fixes `k`, since
`residue (P c) = c = residue (Q c)`.

## Main definitions

* `Charts.IsoPoint.IsResOverK`: the point is residually over `k`.
* `Charts.kIso`: the isometries whose residue map fixes `k`.
* `Charts.KClass`, `Charts.KGraded`: the classes and the graded classes residually over `k`.
* `Charts.kRes`, `Charts.kGrade`, `Charts.kDefField`, `Charts.kGp`: the residue map, the grade,
  the defining field and the graded-trivial subgroup.

## Main results

* `Charts.KClass.exists_smul_eq`: the classes residually over `k` form one orbit.
* `Charts.kDefField_smul`, `Charts.kRes_fix`: the group moves defining fields, and the
  stabilizer of a graded class fixes its defining field.
* `Charts.kGp_trans`, `Charts.kLift`: graded-trivial transitivity on a grade, and the lift.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Cardinal

universe u

namespace Singularity.Charts

noncomputable section

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

variable {L : IntermediateField k (HahnSeries ℝ κ)}

/-! ### Points residually over `k` -/

/-- A point is residually over `k`: `residue (P c) = c` for `c ∈ k`. -/
def IsoPoint.IsResOverK (P : IsoPoint L) : Prop :=
  ∀ c : k, residue (P.1 (algebraMap k L c)) = algebraMap k κ c

theorem IsoPoint.absVal_algebraMap (P : IsoPoint L) {c : k} (hc : c ≠ 0) :
    absVal (P.1 (algebraMap k L c)) = 1 := by
  rw [P.2]
  change absVal (HahnSeries.C (algebraMap k κ c)) = 1
  exact absVal_C ((map_ne_zero (algebraMap k κ)).2 hc)

theorem IsoPoint.absVal_algebraMap_le_one (P : IsoPoint L) (c : k) :
    absVal (P.1 (algebraMap k L c)) ≤ 1 := by
  rw [P.2]
  change absVal (HahnSeries.C (algebraMap k κ c)) ≤ 1
  exact absVal_C_le_one _

variable (L) in
/-- The inclusion of `L` is residually over `k`. -/
theorem IsoPoint.isResOverK_incl : (IsoPoint.incl L).IsResOverK := fun c =>
  Monomialization.residue_C (algebraMap k κ c)

/-- A point with the leading terms of a point residually over `k` is residually over `k`. -/
theorem HasSameLeadingTerms.isResOverK {P Q : IsoPoint L} (h : HasSameLeadingTerms L P.1 Q.1)
    (hP : P.IsResOverK) : Q.IsResOverK := fun c => by
  rcases eq_or_ne c 0 with rfl | hc
  · simp only [map_zero]
    rfl
  rw [← hP c]
  exact Monomialization.residue_eq_of_absVal_sub_lt_one
    ((h _ ((map_ne_zero (algebraMap k L)).2 hc)).trans_eq (P.absVal_algebraMap hc))

theorem HasSameLeadingTerms.isResOverK_iff {P Q : IsoPoint L}
    (h : HasSameLeadingTerms L P.1 Q.1) : P.IsResOverK ↔ Q.IsResOverK :=
  ⟨h.isResOverK, h.symm.isResOverK⟩

/-! ### The isometries over `k` -/

variable (k κ) in
/-- The isometries whose residue map fixes `k`. -/
def kIso : Subgroup (isometryGroup (κ := κ)) where
  carrier := {g | ∀ c : k, residueAut g (algebraMap k κ c) = algebraMap k κ c}
  one_mem' c := by rw [map_one]; rfl
  mul_mem' {g h} hg hh c := by
    rw [map_mul, RingAut.mul_apply]
    rw [show residueAut h (algebraMap k κ c) = algebraMap k κ c from hh c]
    exact hg c
  inv_mem' {g} hg c := by
    rw [map_inv]
    exact (RingEquiv.symm_apply_eq _).2 (hg c).symm

theorem mem_kIso {g : isometryGroup (κ := κ)} :
    g ∈ kIso k κ ↔ ∀ c : k, residueAut g (algebraMap k κ c) = algebraMap k κ c :=
  Iff.rfl

theorem gradedTrivialIso_le_kIso : gradedTrivialIso (κ := κ) ≤ kIso k κ := fun g hg =>
  mem_kIso.2 fun c => by
    rw [residueAut_eq_one_of_mem_gradedTrivial (Subgroup.mem_subgroupOf.1 hg)]
    rfl

/-- The residue map of an isometry over `k`, an automorphism of `κ` over `k`. -/
def kRes : kIso k κ →* (κ ≃ₐ[k] κ) where
  toFun g := AlgEquiv.ofRingEquiv (f := residueAut (g : isometryGroup (κ := κ))) (mem_kIso.1 g.2)
  map_one' := AlgEquiv.ext fun c => by
    change residueAut (1 : isometryGroup (κ := κ)) c = c
    rw [map_one]
    rfl
  map_mul' g h := AlgEquiv.ext fun c => by
    change residueAut ((g : isometryGroup (κ := κ)) * (h : isometryGroup (κ := κ))) c =
      residueAut (g : isometryGroup (κ := κ)) (residueAut (h : isometryGroup (κ := κ)) c)
    rw [map_mul]
    rfl

theorem kRes_apply (g : kIso k κ) (c : κ) :
    kRes g c = residueAut (g : isometryGroup (κ := κ)) c :=
  rfl

/-- An isometry over `k` keeps the points residually over `k`. -/
theorem IsoPoint.IsResOverK.smul {P : IsoPoint L} (hP : P.IsResOverK)
    {g : isometryGroup (κ := κ)} (hg : g ∈ kIso k κ) : (g • P).IsResOverK := fun c => by
  rw [isometryGroup_smul_apply, residue_residueAut g (P.absVal_algebraMap_le_one c), hP c]
  exact mem_kIso.1 hg c

/-- **Transitivity over `k`.** When `Ω` is large over `k` and `trdeg_k L ≤ ℵ₀`, two points
residually over `k` differ by an isometry over `k`. -/
theorem IsoPoint.exists_mem_kIso_smul_eq (hκ : IsLarge k κ) (hL : Algebra.trdeg k L ≤ ℵ₀)
    {P Q : IsoPoint L} (hP : P.IsResOverK) (hQ : Q.IsResOverK) : ∃ g ∈ kIso k κ, g • P = Q := by
  obtain ⟨a, ha, haP⟩ := (hκ L hL).1 P.1 P.2
  obtain ⟨b, hb, hbQ⟩ := (hκ L hL).1 Q.1 Q.2
  let g : isometryGroup (κ := κ) := ⟨b, hb⟩ * (⟨a, ha⟩ : isometryGroup (κ := κ))⁻¹
  have hg : g • P = Q := Subtype.ext <| RingHom.ext fun f => by
    change b (a.symm (P.1 f)) = Q.1 f
    rw [← haP f, RingEquiv.symm_apply_apply, hbQ f]
  refine ⟨g, mem_kIso.2 fun c => ?_, hg⟩
  calc residueAut g (algebraMap k κ c) = residueAut g (residue (P.1 (algebraMap k L c))) := by
        rw [hP c]
    _ = residue ((g • P).1 (algebraMap k L c)) :=
        (residue_residueAut g (P.absVal_algebraMap_le_one c)).symm
    _ = algebraMap k κ c := by rw [hg, hQ c]

/-! ### Classes residually over `k` -/

variable (L) in
/-- The classes of the points residually over `k`. -/
def KClass : SubMulAction (kIso k κ) (PointClass L) where
  carrier := {x | ∃ P : IsoPoint L, P.IsResOverK ∧ P.cls = x}
  smul_mem' g := by
    rintro _ ⟨P, hP, rfl⟩
    exact ⟨(g : isometryGroup (κ := κ)) • P, hP.smul g.2, rfl⟩

theorem mem_kClass {x : PointClass L} :
    x ∈ KClass L ↔ ∃ P : IsoPoint L, P.IsResOverK ∧ P.cls = x :=
  Iff.rfl

theorem incl_cls_mem_kClass : (IsoPoint.incl L).cls ∈ KClass L :=
  ⟨_, IsoPoint.isResOverK_incl L, rfl⟩

/-- **The classes residually over `k` form one orbit** (the `trans` field of the move system). -/
theorem KClass.exists_smul_eq (hκ : IsLarge k κ) (hL : Algebra.trdeg k L ≤ ℵ₀)
    (y y' : KClass L) : ∃ g : kIso k κ, g • y = y' := by
  obtain ⟨y, P, hP, rfl⟩ := y
  obtain ⟨y', Q, hQ, rfl⟩ := y'
  obtain ⟨g, hg, hgPQ⟩ := IsoPoint.exists_mem_kIso_smul_eq hκ hL hP hQ
  exact ⟨⟨g, hg⟩, Subtype.ext (congrArg IsoPoint.cls hgPQ)⟩

/-! ### Graded classes -/

variable (L) in
/-- Points modulo the same leading terms. -/
def gradedSetoid : Setoid (IsoPoint L) where
  r P Q := HasSameLeadingTerms L P.1 Q.1
  iseqv := ⟨fun P => HasSameLeadingTerms.refl P.1, HasSameLeadingTerms.symm,
    HasSameLeadingTerms.trans⟩

variable (L) in
/-- The graded classes of `L`: points modulo the same leading terms. -/
def GradedClass := Quotient (gradedSetoid L)

/-- The graded class of a point. -/
def IsoPoint.gcls (P : IsoPoint L) : GradedClass L := Quotient.mk (gradedSetoid L) P

theorem IsoPoint.gcls_eq_gcls {P Q : IsoPoint L} :
    P.gcls = Q.gcls ↔ HasSameLeadingTerms L P.1 Q.1 :=
  ⟨fun h => Quotient.exact (s := gradedSetoid L) h,
    fun h => Quotient.sound (s := gradedSetoid L) h⟩

instance GradedClass.instMulAction : MulAction (isometryGroup (κ := κ)) (GradedClass L) where
  smul g := Quotient.lift (fun P => (g • P).gcls) fun _ _ h =>
    IsoPoint.gcls_eq_gcls.2 (HasSameLeadingTerms.comp h g.2)
  one_smul x := Quotient.inductionOn x fun _ => rfl
  mul_smul _ _ x := Quotient.inductionOn x fun _ => rfl

theorem isometryGroup_smul_gcls (g : isometryGroup (κ := κ)) (P : IsoPoint L) :
    g • P.gcls = (g • P).gcls :=
  rfl

/-- The graded class of a point class. -/
def PointClass.grade : PointClass L → GradedClass L :=
  Quotient.lift IsoPoint.gcls fun _ _ h => IsoPoint.gcls_eq_gcls.2 (IsNear.hasSameLeadingTerms h)

theorem PointClass.grade_cls (P : IsoPoint L) : PointClass.grade P.cls = P.gcls :=
  rfl

theorem PointClass.grade_smul (g : isometryGroup (κ := κ)) (x : PointClass L) :
    PointClass.grade (g • x) = g • PointClass.grade x :=
  Quotient.inductionOn x fun _ => rfl

variable (L) in
/-- The graded classes of the points residually over `k`. -/
def KGraded : SubMulAction (kIso k κ) (GradedClass L) where
  carrier := {x | ∃ P : IsoPoint L, P.IsResOverK ∧ P.gcls = x}
  smul_mem' g := by
    rintro _ ⟨P, hP, rfl⟩
    exact ⟨(g : isometryGroup (κ := κ)) • P, hP.smul g.2, rfl⟩

theorem mem_kGraded {x : GradedClass L} :
    x ∈ KGraded L ↔ ∃ P : IsoPoint L, P.IsResOverK ∧ P.gcls = x :=
  Iff.rfl

/-- The grade of a class residually over `k`. -/
def kGrade (y : KClass L) : KGraded L :=
  ⟨PointClass.grade (y : PointClass L), by
    obtain ⟨P, hP, e⟩ := mem_kClass.1 y.2
    exact mem_kGraded.2 ⟨P, hP, by rw [← e]; rfl⟩⟩

theorem coe_kGrade (y : KClass L) :
    (kGrade y : GradedClass L) = PointClass.grade (y : PointClass L) :=
  rfl

theorem kGrade_smul (g : kIso k κ) (y : KClass L) : kGrade (g • y) = g • kGrade y :=
  Subtype.ext (PointClass.grade_smul (g : isometryGroup (κ := κ)) (y : PointClass L))

/-! ### The defining field -/

/-- A point with the leading terms of `P` has the residue field of `P`. -/
theorem pointResidueField_le_of_hasSameLeadingTerms {P Q : IsoPoint L}
    (h : HasSameLeadingTerms L P.1 Q.1) : pointResidueField L P ≤ pointResidueField L Q := by
  refine Subfield.closure_le.2 ?_
  rintro _ ⟨f, hf1, rfl⟩
  have hf : f ≠ 0 := by
    rintro rfl
    simp at hf1
  have e : residue (Q.1 f) = residue (P.1 f) :=
    Monomialization.residue_eq_of_absVal_sub_lt_one ((h f hf).trans_eq hf1)
  exact Subfield.subset_closure ⟨f, (h.absVal_eq f).trans hf1, e⟩

theorem pointResidueField_eq_of_hasSameLeadingTerms {P Q : IsoPoint L}
    (h : HasSameLeadingTerms L P.1 Q.1) : pointResidueField L P = pointResidueField L Q :=
  le_antisymm (pointResidueField_le_of_hasSameLeadingTerms h)
    (pointResidueField_le_of_hasSameLeadingTerms h.symm)

/-- An isometry maps the residue field of `P` into the residue field of `g • P`. -/
theorem residueAut_mem_pointResidueField (g : isometryGroup (κ := κ)) (P : IsoPoint L) {c : κ}
    (hc : c ∈ pointResidueField L P) : residueAut g c ∈ pointResidueField L (g • P) := by
  have hle : pointResidueField L P ≤
      (pointResidueField L (g • P)).comap (residueAut g).toRingHom := by
    refine Subfield.closure_le.2 ?_
    rintro _ ⟨f, hf1, rfl⟩
    rw [SetLike.mem_coe, Subfield.mem_comap]
    refine Subfield.subset_closure ⟨f, ?_, ?_⟩
    · rw [isometryGroup_smul_apply, mem_isometryGroup.1 g.2, hf1]
    · rw [isometryGroup_smul_apply, residue_residueAut g hf1.le]
      rfl
  exact hle hc

/-- An isometry keeping the leading terms of `P` fixes the residue field of `P`. -/
theorem residueAut_apply_of_hasSameLeadingTerms (g : isometryGroup (κ := κ)) (P : IsoPoint L)
    (h : HasSameLeadingTerms L P.1 (g • P).1) {c : κ} (hc : c ∈ pointResidueField L P) :
    residueAut g c = c := by
  have hle : pointResidueField L P ≤
      RingHom.eqLocusField (residueAut g).toRingHom (RingHom.id κ) := by
    refine Subfield.closure_le.2 ?_
    rintro _ ⟨f, hf1, rfl⟩
    have hf : f ≠ 0 := by
      rintro rfl
      simp at hf1
    change residueAut g (residue (P.1 f)) = residue (P.1 f)
    rw [← residue_residueAut g hf1.le]
    refine Monomialization.residue_eq_of_absVal_sub_lt_one ?_
    have h1 := h f hf
    rw [isometryGroup_smul_apply, hf1] at h1
    exact h1
  exact hle hc

/-- The residue field of a graded class. -/
def gradedResidueField : GradedClass L → Subfield κ :=
  Quotient.lift (pointResidueField L) fun _ _ h => pointResidueField_eq_of_hasSameLeadingTerms h

/-- The defining field of a graded class residually over `k`: the residue field of a
representative, a field over `k`. -/
def kDefField (x : KGraded L) : IntermediateField k κ :=
  (gradedResidueField (x : GradedClass L)).toIntermediateField fun c => by
    obtain ⟨P, hP, e⟩ := mem_kGraded.1 x.2
    rw [← e]
    exact algebraMap_mem_pointResidueField P hP c

theorem mem_kDefField_mk {P : IsoPoint L} (h : P.gcls ∈ KGraded L) {c : κ} :
    c ∈ kDefField ⟨P.gcls, h⟩ ↔ c ∈ pointResidueField L P :=
  Iff.rfl

/-- The group moves defining fields along its action. -/
theorem kDefField_smul (g : kIso k κ) (x : KGraded L) {c : κ} (hc : c ∈ kDefField x) :
    kRes g c ∈ kDefField (g • x) := by
  obtain ⟨x, P, hP, rfl⟩ := x
  exact residueAut_mem_pointResidueField (g : isometryGroup (κ := κ)) P hc

/-- The stabilizer of a graded class fixes its defining field. -/
theorem kRes_fix (g : kIso k κ) (x : KGraded L) (h : g • x = x) {c : κ}
    (hc : c ∈ kDefField x) : kRes g c = c := by
  obtain ⟨x, P, hP, rfl⟩ := x
  have e : ((g : isometryGroup (κ := κ)) • P).gcls = P.gcls := congrArg Subtype.val h
  exact residueAut_apply_of_hasSameLeadingTerms _ P (IsoPoint.gcls_eq_gcls.1 e).symm hc

/-! ### The graded-trivial subgroup and the lift -/

variable (k κ) in
/-- The graded-trivial isometries over `k`. -/
def kGp : Subgroup (kIso k κ) :=
  (gradedTrivialIso (κ := κ)).subgroupOf (kIso k κ)

theorem mem_kGp {g : kIso k κ} :
    g ∈ kGp k κ ↔ ((g : isometryGroup (κ := κ)) : Ω ≃+* Ω) ∈ gradedTrivial :=
  Subgroup.mem_subgroupOf.trans Subgroup.mem_subgroupOf

theorem kGp_normal : (kGp k κ).Normal :=
  haveI := normal_gradedTrivial_subgroupOf (κ := κ)
  Subgroup.normal_subgroupOf

theorem kGp_res {g : kIso k κ} (hg : g ∈ kGp k κ) : kRes g = 1 :=
  AlgEquiv.ext fun c => by
    rw [kRes_apply, residueAut_eq_one_of_mem_gradedTrivial (mem_kGp.1 hg)]
    rfl

theorem kGp_grade {g : kIso k κ} (hg : g ∈ kGp k κ) (x : KGraded L) : g • x = x := by
  obtain ⟨x, P, hP, rfl⟩ := x
  have e : ((g : isometryGroup (κ := κ)) • P).gcls = P.gcls :=
    IsoPoint.gcls_eq_gcls.2 (hasSameLeadingTerms_comp_of_mem_gradedTrivial P.1 (mem_kGp.1 hg)).symm
  exact Subtype.ext e

/-- Two classes residually over `k` with the same grade differ by a graded-trivial isometry. -/
theorem kGp_trans {p : ℕ} [Fact p.Prime] [CharP κ p] [IsAlgClosed κ]
    (h0 : ℵ₀ < Algebra.trdeg k κ) (y y' : KClass L) (h : kGrade y = kGrade y') :
    ∃ g ∈ kGp k κ, g • y = y' := by
  obtain ⟨y, P, hP, rfl⟩ := y
  obtain ⟨y', Q, hQ, rfl⟩ := y'
  have e : P.gcls = Q.gcls := congrArg Subtype.val h
  obtain ⟨ρ, hρ, hρP⟩ :=
    IsoPoint.exists_gradedTrivial_of_hasSameLeadingTerms h0 (IsoPoint.gcls_eq_gcls.1 e)
  let gi : isometryGroup (κ := κ) := ⟨ρ, gradedTrivial_le_isometryGroup hρ⟩
  have hgi : gi ∈ gradedTrivialIso (κ := κ) := Subgroup.mem_subgroupOf.2 hρ
  have hgP : gi • P = Q := Subtype.ext hρP
  exact ⟨⟨gi, gradedTrivialIso_le_kIso hgi⟩, Subgroup.mem_subgroupOf.2 hgi,
    Subtype.ext (congrArg IsoPoint.cls hgP)⟩

/-- **The lift over `k`.** An automorphism of `κ` over `k` fixing the defining field of the grade
of `y` is the residue map of an isometry over `k` fixing `y`. -/
theorem kLift {p : ℕ} [Fact p.Prime] [CharP κ p] [IsAlgClosed κ]
    (h0 : ℵ₀ < Algebra.trdeg k κ) (y : KClass L) (τ : κ ≃ₐ[k] κ)
    (hτ : ∀ c ∈ kDefField (kGrade y), τ c = c) : ∃ g : kIso k κ, g • y = y ∧ kRes g = τ := by
  obtain ⟨y, P, hP, rfl⟩ := y
  obtain ⟨g, hg, hgτ, hk⟩ := exists_isometry_smul_eq_residueAut_of_residue_eq h0 P hP
    τ.toRingEquiv fun c hc => hτ c hc
  exact ⟨⟨g, mem_kIso.2 hk⟩, Subtype.ext hg, AlgEquiv.ext fun c => DFunLike.congr_fun hgτ c⟩

end

end Singularity.Charts
