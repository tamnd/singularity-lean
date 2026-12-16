/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.System.Transformed
import Singularity.Charts.Letter.System.Transitive

/-!
# The bound for the classes over `k`

Block B3.2b of round R1 of Statement C (issue #1435), item 2b-6: the axiom `bound` of the move
system on the classes over `k`.

Let `x₀ = [P]` and `x = [Q]`, and let `κ₀` be the defining field of the grade of `x₀`. Take for
`Z'` the closure over `κ₀` of the residue field of the compositum `L = P(K) ⊔ Q(K)` at its
inclusion. If `σ` fixes `x₀` and its residue map fixes `Z'`, the lift at the inclusion of `L`
gives an isometric `k`-automorphism `g` that fixes `L` pointwise, hence fixes `x₀` and `x`, with
the same residue map as `σ`. Then `g⁻¹ σ` fixes `x₀` and has trivial residue map, so it fixes `Z`
and the hypothesis gives `g⁻¹ σ • x = x`. Hence `σ • x = x`.

For the rank, residues of `L` algebraically independent over `κ₀` lift to a Gauss tuple of radius
`1` over `P(K)`, which is algebraically independent over `P(K)` inside `P(K) ⊔ Q(K)`. The latter
is algebraic over `P(K)` and the image under `Q` of a transcendence basis of `K`, so the number of
these residues is at most `trdeg_k K`.

## Main definitions

* `pairField`: the compositum of the images of two points over `k`.

## Main results

* `exists_smul_eq_self_pair_res_eq`: an automorphism of `κ` over `k` fixing the residue field of
  the compositum is the residue map of an isometric `k`-automorphism fixing both classes.
* `algebraicIndependent_of_residue`: residues independent over the defining field of `[P]` lift
  to a family algebraically independent over `P(K)`.
* `enatCard_le_of_mem_pairField`: such a family in the compositum has at most `trdeg_k K`
  members.
* `eRk_pointResidueField_pairField_le`: the residue field of the compositum has rank at most
  `trdeg_k K` over the defining field of `[P]`.
* `bound`: the axiom `bound`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Set

universe u

namespace Singularity.Charts.Letter

noncomputable section

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

variable {K : IntermediateField k (HahnSeries ℝ κ)}

/-- The compositum of the images of two points over `k`. -/
def pairField (P Q : pointsOver K) : IntermediateField k (HahnSeries ℝ κ) :=
  P.1.fieldRange ⊔ Q.1.fieldRange

theorem left_mem_pairField (P Q : pointsOver K) (f : K) : P.1 f ∈ pairField P Q :=
  (le_sup_left : P.1.fieldRange ≤ pairField P Q) (AlgHom.mem_fieldRange.2 ⟨f, rfl⟩)

theorem right_mem_pairField (P Q : pointsOver K) (f : K) : Q.1 f ∈ pairField P Q :=
  (le_sup_right : Q.1.fieldRange ≤ pairField P Q) (AlgHom.mem_fieldRange.2 ⟨f, rfl⟩)

/-! ### The lift at the compositum -/

/-- An automorphism of `κ` over `k` fixing the residue field of the compositum of `P(K)` and
`Q(K)` is the residue map of an isometric `k`-automorphism fixing the classes of `P` and `Q`. -/
theorem exists_smul_eq_self_pair_res_eq {p : ℕ} [Fact p.Prime] [CharP k p] [IsAlgClosed κ]
    (h0 : Cardinal.aleph0 < Algebra.trdeg k κ) (P Q : pointsOver K) (τ : κ ≃ₐ[k] κ)
    (hτ : ∀ c ∈ pointResidueField (pairField P Q) (IsoPoint.incl _), τ c = c) :
    ∃ g : isometricAut k κ, g • mkPointClassOver P = mkPointClassOver P ∧
      g • mkPointClassOver Q = mkPointClassOver Q ∧ isometricAut.res g = τ := by
  have : CharP κ p := charP_of_injective_algebraMap (algebraMap k κ).injective p
  obtain ⟨g, hg, hgτ⟩ := exists_isometry_smul_eq_self_residueAut h0
    (IsoPoint.incl (pairField P Q)) τ.toRingEquiv fun c hc => hτ c hc
  have hfix : ∀ x ∈ pairField P Q, (g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) x = x :=
    fun x hx => congrArg (fun R : IsoPoint (pairField P Q) => R.1 ⟨x, hx⟩) hg
  have hk : ∀ c : k, (g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) (algebraMap k (HahnSeries ℝ κ) c) =
      algebraMap k (HahnSeries ℝ κ) c := fun c => hfix _ (IntermediateField.algebraMap_mem _ c)
  have hP : smulPt (isometricAut.ofIso g hk) P = P :=
    Subtype.ext (AlgHom.ext fun f => hfix _ (left_mem_pairField P Q f))
  have hQ : smulPt (isometricAut.ofIso g hk) Q = Q :=
    Subtype.ext (AlgHom.ext fun f => hfix _ (right_mem_pairField P Q f))
  refine ⟨isometricAut.ofIso g hk, ?_, ?_, AlgEquiv.ext fun c => DFunLike.congr_fun hgτ c⟩
  · rw [smul_mkPointClassOver, hP]
  · rw [smul_mkPointClassOver, hQ]

/-! ### The rank of the residue field of the compositum -/

/-- Residues algebraically independent over the defining field of the graded class of `P` lift to
a family algebraically independent over `P(K)`: a Gauss tuple of radius `1`. -/
theorem algebraicIndependent_of_residue {P : pointsOver K} {ι : Type*}
    {u : ι → HahnSeries ℝ κ} (h1 : ∀ i, absVal (u i) ≤ 1)
    (hind : AlgebraicIndependent (defField (mkGradedEmbedding P)) fun i => residue (u i)) :
    AlgebraicIndependent P.1.fieldRange u := by
  have e : IntermediateField.adjoin k (residueFieldImage P.1) = defField (mkGradedEmbedding P) := by
    rw [← coe_defField_mk, IntermediateField.adjoin_self]
  rw [← e] at hind
  exact (isGaussTuple_fieldRange_of_algebraicIndependent P.1 h1 hind).algebraicIndependent
    fun _ => one_pos

/-- A family in the compositum of `P(K)` and `Q(K)` algebraically independent over `P(K)` has at
most `trdeg_k K` members: the compositum is algebraic over `P(K)` and the image under `Q` of a
transcendence basis of `K`. -/
theorem enatCard_le_of_mem_pairField {n : ℕ} (hn : Algebra.trdeg k K ≤ n) {P Q : pointsOver K}
    {ι : Type*} {u : ι → HahnSeries ℝ κ} (hu : ∀ i, u i ∈ pairField P Q)
    (hind : AlgebraicIndependent P.1.fieldRange u) : ENat.card ι ≤ n := by
  obtain ⟨B, hB⟩ := exists_isTranscendenceBasis k K
  set M := AlgebraicIndependent.matroid P.1.fieldRange (HahnSeries ℝ κ)
  set A := range (algebraMap P.1.fieldRange (HahnSeries ℝ κ)) ∪ Q.1 '' B
  have hM : M.closure (Q.1 '' B) =
      (AlgebraicIndependent.matroid k (HahnSeries ℝ κ)).closure A :=
    Dimension.closure_algebraicMatroid_tower (K := k) _
  have hL : (pairField P Q : Set (HahnSeries ℝ κ)) ⊆ M.closure (Q.1 '' B) := by
    rw [hM, ← Dimension.coe_closureField]
    refine SetLike.coe_subset_coe.2 (sup_le (fun x hx => ?_) fun x hx => ?_)
    · rw [← SetLike.mem_coe, Dimension.coe_closureField]
      exact Matroid.subset_closure _ _ (subset_univ _) (Or.inl ⟨⟨x, hx⟩, rfl⟩)
    · obtain ⟨y, rfl⟩ := AlgHom.mem_fieldRange.1 hx
      rw [← SetLike.mem_coe, Dimension.coe_closureField]
      have hy : y ∈ (AlgebraicIndependent.matroid k K).closure B := by
        rw [(AlgebraicIndependent.matroid_isBase_iff.2 hB).closure_eq]
        exact mem_univ _
      exact Matroid.closure_subset_closure _ subset_union_right
        (Dimension.map_mem_closure_algebraicMatroid Q.1 Q.1.toRingHom.injective hy)
  have hI : M.Indep (range u) := by
    rw [AlgebraicIndependent.matroid_indep_iff]
    exact hind.to_subtype_range
  have hB' : B.encard ≤ n := Cardinal.toENat_le_natCast.2 (hB.cardinalMk_eq_trdeg.trans_le hn)
  calc ENat.card ι = (range u).encard := by
        rw [← encard_univ, ← hind.injective.encard_image, image_univ]
    _ ≤ M.eRk (M.closure (Q.1 '' B)) := hI.encard_le_eRk_of_subset (range_subset_iff.2 fun i =>
        hL (hu i))
    _ = M.eRk (Q.1 '' B) := M.eRk_closure_eq _
    _ ≤ (Q.1 '' B).encard := M.eRk_le_encard _
    _ ≤ B.encard := encard_image_le _ _
    _ ≤ n := hB'

/-- **The rank bound.** For `trdeg_k K ≤ n`, the residue field of the compositum of `P(K)` and
`Q(K)` has rank at most `n` over the defining field of the graded class of `P`. -/
theorem eRk_pointResidueField_pairField_le {n : ℕ} (hn : Algebra.trdeg k K ≤ n)
    (P Q : pointsOver K) :
    (AlgebraicIndependent.matroid (defField (mkGradedEmbedding P)) κ).eRk
      (pointResidueField (pairField P Q) (IsoPoint.incl _)) ≤ n := by
  set M := AlgebraicIndependent.matroid (defField (mkGradedEmbedding P)) κ
  set G := {x | ∃ f : pairField P Q, absVal ((IsoPoint.incl (pairField P Q)).1 f) = 1 ∧
    residue ((IsoPoint.incl (pairField P Q)).1 f) = x}
  have hR : (pointResidueField (pairField P Q) (IsoPoint.incl _) : Set κ) ⊆ M.closure G := by
    have e := Dimension.coe_closureField (κ₀ := defField (mkGradedEmbedding P)) (κ := κ) G
    intro x hx
    have hx' := (Subfield.closure_le
      (t := (Dimension.closureField (defField (mkGradedEmbedding P)) G).toSubfield)).2
      (by rw [IntermediateField.coe_toSubfield, e]; exact M.subset_closure G (subset_univ _)) hx
    exact (Set.ext_iff.1 e x).1 hx'
  obtain ⟨I, hI⟩ := M.exists_isBasis G (subset_univ _)
  have hIG : ∀ i : I, ∃ f : pairField P Q, absVal ((IsoPoint.incl (pairField P Q)).1 f) = 1 ∧
      residue ((IsoPoint.incl (pairField P Q)).1 f) = i := fun i => hI.subset i.2
  choose f hf1 hfr using hIG
  have hind : AlgebraicIndependent (defField (mkGradedEmbedding P))
      fun i => residue ((IsoPoint.incl (pairField P Q)).1 (f i)) := by
    rw [show (fun i => residue ((IsoPoint.incl (pairField P Q)).1 (f i))) = ((↑) : I → κ) from
      funext hfr]
    exact AlgebraicIndependent.matroid_indep_iff.1 hI.indep
  calc M.eRk (pointResidueField (pairField P Q) (IsoPoint.incl _))
      ≤ M.eRk (M.closure G) := M.eRk_mono hR
    _ = I.encard := by rw [M.eRk_closure_eq, hI.encard_eq_eRk]
    _ ≤ n := enatCard_le_of_mem_pairField hn (fun i => (f i).2)
        (algebraicIndependent_of_residue (fun i => (hf1 i).le) hind)

/-! ### The axiom `bound` -/

/-- **The axiom `bound`.** For `trdeg_k K ≤ n`, if every isometric `k`-automorphism fixing `x₀`
and with residue map fixing `Z` fixes `x`, then the same holds for a flat `Z'` of rank at most `n`
over the defining field of the grade of `x₀`. -/
theorem bound {p : ℕ} [Fact p.Prime] [CharP k p] [IsAlgClosed κ]
    (h0 : Cardinal.aleph0 < Algebra.trdeg k κ) {n : ℕ} (hn : Algebra.trdeg k K ≤ n)
    (x₀ x : PointClassOver K) (Z : Set κ)
    (hZ : ∀ σ : isometricAut k κ, σ • x₀ = x₀ → (∀ t ∈ Z, isometricAut.res σ t = t) →
      σ • x = x) :
    ∃ Z' : Set κ, (AlgebraicIndependent.matroid (defField (grade x₀)) κ).IsFlat Z' ∧
      (AlgebraicIndependent.matroid (defField (grade x₀)) κ).eRk Z' ≤ n ∧
      ∀ σ : isometricAut k κ, σ • x₀ = x₀ → (∀ t ∈ Z', isometricAut.res σ t = t) →
        σ • x = x := by
  obtain ⟨P, rfl⟩ := exists_eq_mkPointClassOver x₀
  obtain ⟨Q, rfl⟩ := exists_eq_mkPointClassOver x
  set M := AlgebraicIndependent.matroid (defField (grade (mkPointClassOver P))) κ
  set R : Set κ := (pointResidueField (pairField P Q) (IsoPoint.incl _) : Set κ)
  refine ⟨M.closure R, M.isFlat_closure R, ?_, fun σ hσ hσZ => ?_⟩
  · rw [M.eRk_closure_eq]
    exact eRk_pointResidueField_pairField_le hn P Q
  obtain ⟨g, hgP, hgQ, hg⟩ := exists_smul_eq_self_pair_res_eq h0 P Q (isometricAut.res σ)
    fun c hc => hσZ c (M.subset_closure R (subset_univ _) hc)
  have h1 : (g⁻¹ * σ) • mkPointClassOver P = mkPointClassOver P := by
    rw [mul_smul, hσ, inv_smul_eq_iff, hgP]
  have h2 : ∀ t ∈ Z, isometricAut.res (g⁻¹ * σ) t = t := fun t _ => by
    rw [map_mul, map_inv, hg, inv_mul_cancel]
    rfl
  have h3 := hZ _ h1 h2
  rwa [mul_smul, inv_smul_eq_iff, hgQ] at h3

end

end Singularity.Charts.Letter
