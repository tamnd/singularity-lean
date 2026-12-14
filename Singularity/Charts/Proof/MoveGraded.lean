/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.MovePoint

/-!
# Graded classes and equivariant permutations

Two ring homs `P, Q` of a subfield `L` of `Ω = κ((t^ℝ))` have the same leading terms when
`|Q f - P f| < |P f|` for every `f ≠ 0`. This is an equivalence relation, coarser than nearness.
The graded classes of a point `P` are the point classes with the leading terms of `P`.

The graded-trivial automorphisms (`Charts.gradedTrivial`) map the graded classes of `P` to
themselves, so they lie in the stabilizer `Charts.gradedStabilizer P` of this set inside the
isometries. The permutations of the graded classes that commute with the graded-trivial action
form the group `Charts.equivariantPerms P`, and the stabilizer acts on it by conjugation, since
the graded-trivial automorphisms are normal among the isometries. This is the group and the
action that the matroid bound of the `Θ` build is about.

## Main results

* `Charts.HasSameLeadingTerms`, an equivalence relation implied by nearness.
* `Charts.gradedClasses`, `Charts.mem_gradedClasses`.
* `Charts.gradedStabilizer`, `Charts.gradedTrivial_subgroupOf_le_gradedStabilizer`.
* `Charts.IsoPoint.exists_gradedTrivial_of_hasSameLeadingTerms`,
  `Charts.exists_gradedTrivial_smul_eq`: two points with the same leading terms differ by a
  graded-trivial automorphism, so these act transitively on the graded classes.
* `Charts.equivariantPerms` and its `MulDistribMulAction` by the stabilizer.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Cardinal Pointwise

universe u

namespace Singularity.Charts

noncomputable section

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

variable (L : IntermediateField k (HahnSeries ℝ κ))

/-- `Q` has the leading terms of `P`: `|Q f - P f| < |P f|` for every `f ≠ 0`. -/
def HasSameLeadingTerms (P Q : L →+* Ω) : Prop :=
  ∀ f : L, f ≠ 0 → absVal (Q f - P f) < absVal (P f)

variable {L}

theorem HasSameLeadingTerms.absVal_eq {P Q : L →+* Ω} (h : HasSameLeadingTerms L P Q) (f : L) :
    absVal (Q f) = absVal (P f) := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · exact Valuation.map_eq_of_sub_lt _ (h f hf)

theorem HasSameLeadingTerms.refl (P : L →+* Ω) : HasSameLeadingTerms L P P := fun f hf => by
  simpa using (absVal (κ := κ)).pos_iff.2 ((map_ne_zero P).2 hf)

theorem HasSameLeadingTerms.symm {P Q : L →+* Ω} (h : HasSameLeadingTerms L P Q) :
    HasSameLeadingTerms L Q P := fun f hf => by
  rw [Valuation.map_sub_swap, h.absVal_eq f]
  exact h f hf

theorem HasSameLeadingTerms.trans {P Q R : L →+* Ω} (h : HasSameLeadingTerms L P Q)
    (h' : HasSameLeadingTerms L Q R) : HasSameLeadingTerms L P R := fun f hf => by
  have e : R f - P f = (R f - Q f) + (Q f - P f) := by ring
  rw [e]
  exact Valuation.map_add_lt _ ((h' f hf).trans_eq (h.absVal_eq f)) (h f hf)

theorem IsNear.hasSameLeadingTerms {P Q : L →+* Ω} (h : IsNear L P Q) :
    HasSameLeadingTerms L P Q := fun f hf => by
  obtain ⟨ϑ, hϑ, h⟩ := h
  exact (h f).trans_lt
    (mul_lt_of_lt_one_left ((absVal (κ := κ)).pos_iff.2 ((map_ne_zero P).2 hf)) hϑ)

/-- A graded-trivial automorphism keeps the leading terms. -/
theorem hasSameLeadingTerms_comp_of_mem_gradedTrivial (P : L →+* Ω) {g : Ω ≃+* Ω}
    (hg : g ∈ gradedTrivial) : HasSameLeadingTerms L P (g.toRingHom.comp P) := fun f hf =>
  hg (P f) ((map_ne_zero P).2 hf)

/-- An isometry keeps the relation. -/
theorem HasSameLeadingTerms.comp {P Q : L →+* Ω} (h : HasSameLeadingTerms L P Q) {g : Ω ≃+* Ω}
    (hg : IsIsometric g) : HasSameLeadingTerms L (g.toRingHom.comp P) (g.toRingHom.comp Q) :=
  fun f hf => by
    change absVal (g (Q f) - g (P f)) < absVal (g (P f))
    rw [← map_sub, hg, hg]
    exact h f hf

variable (L)

/-- The graded classes of `P`: the point classes with the leading terms of `P`. -/
def gradedClasses (P : IsoPoint L) : Set (PointClass L) :=
  {x | ∃ Q : IsoPoint L, HasSameLeadingTerms L P.1 Q.1 ∧ Q.cls = x}

variable {L}

theorem mem_gradedClasses {P Q : IsoPoint L} :
    Q.cls ∈ gradedClasses L P ↔ HasSameLeadingTerms L P.1 Q.1 := by
  refine ⟨?_, fun h => ⟨Q, h, rfl⟩⟩
  rintro ⟨Q', h, e⟩
  exact h.trans (IsNear.hasSameLeadingTerms (IsoPoint.cls_eq_cls.1 e))

/-- The graded-trivial automorphisms, as a subgroup of the isometries. -/
abbrev gradedTrivialIso : Subgroup (isometryGroup (κ := κ)) :=
  (gradedTrivial (κ := κ)).subgroupOf isometryGroup

theorem smul_mem_gradedClasses {P : IsoPoint L} {g : isometryGroup (κ := κ)}
    (hg : g ∈ gradedTrivialIso) {x : PointClass L} (hx : x ∈ gradedClasses L P) :
    g • x ∈ gradedClasses L P := by
  obtain ⟨Q, hQ, rfl⟩ := hx
  rw [isometryGroup_smul_cls, mem_gradedClasses]
  exact hQ.trans (hasSameLeadingTerms_comp_of_mem_gradedTrivial Q.1 hg)

variable (L)

/-- The isometries mapping the graded classes of `P` onto themselves. -/
def gradedStabilizer (P : IsoPoint L) : Subgroup (isometryGroup (κ := κ)) :=
  MulAction.stabilizer (isometryGroup (κ := κ)) (gradedClasses L P)

variable {L}

theorem gradedTrivial_subgroupOf_le_gradedStabilizer (P : IsoPoint L) :
    gradedTrivialIso (κ := κ) ≤ gradedStabilizer L P := by
  intro g hg
  rw [gradedStabilizer, MulAction.mem_stabilizer_iff]
  ext y
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  refine ⟨fun hy => ?_, smul_mem_gradedClasses (inv_mem hg)⟩
  simpa using smul_mem_gradedClasses hg hy

/-- **Graded-trivial transitivity, points.** Two points with the same leading terms differ by a
graded-trivial automorphism. -/
theorem IsoPoint.exists_gradedTrivial_of_hasSameLeadingTerms {p : ℕ} [Fact p.Prime] [CharP κ p]
    [IsAlgClosed κ] (h0 : ℵ₀ < Algebra.trdeg k κ) {P Q : IsoPoint L}
    (h : HasSameLeadingTerms L P.1 Q.1) :
    ∃ g ∈ gradedTrivial (κ := κ), g.toRingHom.comp P.1 = Q.1 := by
  obtain ⟨g, hg, hgP⟩ := exists_gradedTrivial_comp_eq h0 P.1 Q.1 h
  exact ⟨g, hg, RingHom.ext hgP⟩

/-- The graded-trivial automorphisms act transitively on the graded classes of `P`. -/
theorem exists_gradedTrivial_smul_eq {p : ℕ} [Fact p.Prime] [CharP κ p] [IsAlgClosed κ]
    (h0 : ℵ₀ < Algebra.trdeg k κ) (P : IsoPoint L) {x y : PointClass L}
    (hx : x ∈ gradedClasses L P) (hy : y ∈ gradedClasses L P) :
    ∃ g ∈ gradedTrivialIso (κ := κ), g • x = y := by
  obtain ⟨Q, hQ, rfl⟩ := hx
  obtain ⟨R, hR, rfl⟩ := hy
  obtain ⟨g, hg, hgQ⟩ :=
    IsoPoint.exists_gradedTrivial_of_hasSameLeadingTerms h0 (hQ.symm.trans hR)
  refine ⟨⟨g, gradedTrivial_le_isometryGroup hg⟩, Subgroup.mem_subgroupOf.2 hg, ?_⟩
  rw [isometryGroup_smul_cls]
  congr 1
  exact Subtype.ext hgQ

/-- The stabilizer acts on the graded classes. -/
instance (P : IsoPoint L) : MulAction (gradedStabilizer L P) (gradedClasses L P) where
  smul s x := ⟨(s : isometryGroup (κ := κ)) • (x : PointClass L), by
    have hs : (s : isometryGroup (κ := κ)) • gradedClasses L P = gradedClasses L P := s.2
    exact hs.subset (Set.smul_mem_smul_set x.2)⟩
  one_smul x := Subtype.ext (one_smul _ (x : PointClass L))
  mul_smul s s' x := Subtype.ext (mul_smul (s : isometryGroup (κ := κ)) s' (x : PointClass L))

theorem gradedStabilizer_smul_coe {P : IsoPoint L} (s : gradedStabilizer L P)
    (x : gradedClasses L P) :
    ((s • x : gradedClasses L P) : PointClass L) = (s : isometryGroup (κ := κ)) • x := rfl

variable (L)

/-- **The equivariant permutations.** Permutations of the graded classes of `P` that commute
with the action of the graded-trivial automorphisms. -/
def equivariantPerms (P : IsoPoint L) : Subgroup (Equiv.Perm (gradedClasses L P)) where
  carrier := {π | ∀ t : gradedStabilizer L P, (t : isometryGroup (κ := κ)) ∈ gradedTrivialIso →
    ∀ x, π (t • x) = t • π x}
  one_mem' _ _ _ := rfl
  mul_mem' {π π'} hπ hπ' t ht x := by
    change π (π' (t • x)) = t • π (π' x)
    rw [hπ' t ht, hπ t ht]
  inv_mem' {π} hπ t ht x := by
    change π.symm (t • x) = t • π.symm x
    rw [Equiv.symm_apply_eq, hπ t ht, Equiv.apply_symm_apply]

variable {L}

/-- Conjugation of a permutation of the graded classes by an element of the stabilizer. -/
def conjPerm {P : IsoPoint L} (s : gradedStabilizer L P) (π : Equiv.Perm (gradedClasses L P)) :
    Equiv.Perm (gradedClasses L P) :=
  MulAction.toPermHom _ _ s * π * (MulAction.toPermHom _ _ s)⁻¹

theorem conjPerm_apply {P : IsoPoint L} (s : gradedStabilizer L P)
    (π : Equiv.Perm (gradedClasses L P)) (x : gradedClasses L P) :
    conjPerm s π x = s • π (s⁻¹ • x) := by
  rw [conjPerm, ← map_inv]
  rfl

theorem conjPerm_mem {P : IsoPoint L} (s : gradedStabilizer L P)
    {π : Equiv.Perm (gradedClasses L P)} (hπ : π ∈ equivariantPerms L P) :
    conjPerm s π ∈ equivariantPerms L P := by
  intro t ht x
  have hu : ((s⁻¹ * t * s : gradedStabilizer L P) : isometryGroup (κ := κ)) ∈
      gradedTrivialIso := by
    have := normal_gradedTrivial_subgroupOf.conj_mem _ ht ((s : isometryGroup (κ := κ))⁻¹)
    simpa [mul_assoc] using this
  have e : s⁻¹ • t • x = (s⁻¹ * t * s) • s⁻¹ • x := by
    rw [smul_smul, smul_smul, mul_assoc, mul_assoc, mul_inv_cancel, mul_one]
  rw [conjPerm_apply, conjPerm_apply, e, hπ _ hu, smul_smul, smul_smul]
  congr 1
  group

/-- **The stabilizer acts on the equivariant permutations by conjugation.** -/
instance (P : IsoPoint L) :
    MulDistribMulAction (gradedStabilizer L P) (equivariantPerms L P) where
  smul s π := ⟨conjPerm s π, conjPerm_mem s π.2⟩
  one_smul π := Subtype.ext <| by
    change conjPerm 1 π.1 = π.1
    simp only [conjPerm, map_one]
    group
  mul_smul s s' π := Subtype.ext <| by
    change conjPerm (s * s') π.1 = conjPerm s (conjPerm s' π.1)
    simp only [conjPerm, map_mul]
    group
  smul_mul s π π' := Subtype.ext <| by
    change conjPerm s (π.1 * π'.1) = conjPerm s π.1 * conjPerm s π'.1
    simp only [conjPerm]
    group
  smul_one s := Subtype.ext <| by
    change conjPerm s 1 = 1
    simp only [conjPerm]
    group

theorem coe_gradedStabilizer_smul {P : IsoPoint L} (s : gradedStabilizer L P)
    (π : equivariantPerms L P) : ((s • π : equivariantPerms L P) : Equiv.Perm _) = conjPerm s π :=
  rfl

end

end Singularity.Charts
