/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.Flow.ConjugateCover
import Singularity.Charts.Letter.Flow.CoverChange
import Singularity.Charts.Letter.Flow.WordFamily

/-!
# Conjugating by a legal move

Part of block B3.4a of round R1 of Statement C (issue #1435). A legal move `(i, true)` with
parameters `b` at a class `y` is a bijection from the fibre of `grade` through `y` to the fibre
through the moved class. Conjugating by it carries the finite rank support group at the moved class
to the one at `y` (`moveConj`). Both the bijection and its inverse commute with every group element
that fixes `b`, which gives membership on both sides with the support grown by `b`, and also
equivariance for the automorphisms of `κ` over the defining field of `y` with `b` adjoined
(`moveConj_smul`).

When `(u, h)` extends a conjugation stable shape equivariantly, the conjugated values of `h` at the
moved class are values of `h` at `y` at partner tuples: the move conjugates the runs of the shape.
So an additive cover of `h` at the moved class, conjugated by the move, is an additive cover of `h`
at `y` over the larger field (`isAdditiveCover_moveConj`, from
`IsAdditiveCover.map_mulEquiv_of_partner`).

* `moveFiberEquiv_smul_of_res_eq`, `moveFiberEquiv_symm_smul_of_res_eq`: the move bijection and
  its inverse commute with group elements that fix the parameters.
* `permCongr_mem_finiteRankSupportSubgroup`: conjugation by such a bijection keeps the finite rank
  support group.
* `moveConj`, `moveConj_apply`, `moveConj_smul`: the conjugation isomorphism, its defining identity
  and its equivariance.
* `isAdditiveCover_moveConj`: the conjugated cover.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Set MvPolynomial

namespace Singularity.Charts.Letter

universe u

variable {F κ : Type u} [Field F] [Field κ] [Algebra F κ] {𝒜 Y Ξ I : Type*} [Group 𝒜]
  [MulAction 𝒜 Y] [MulAction 𝒜 Ξ] {N n : ℕ} {S : Words.MoveSystem F κ 𝒜 Y Ξ I N n}

open Words.MoveSystem

local notation "𝔸" => AlgebraicIndependent.matroid F κ

/-- A legal move commutes, on the fibre, with every group element that fixes its parameters. -/
theorem moveFiberEquiv_smul_of_res_eq (l : I × Bool) {c : Fin N → κ} {y : Y} (hc : S.IsLegal y c)
    {g : 𝒜} (hg : ∀ j, S.res g (c j) = c j) {x x' : S.Fiber y} (hx : x'.1 = g • x.1) :
    (S.moveFiberEquiv l hc x').1 = g • (S.moveFiberEquiv l hc x).1 := by
  show S.mv l c x'.1 = g • S.mv l c x.1
  rw [hx, S.smul_move_of_res_eq l (hc.of_grade_eq x.2) hg]

/-- The inverse of a legal move commutes, on the fibre, with every group element that fixes its
parameters. -/
theorem moveFiberEquiv_symm_smul_of_res_eq (l : I × Bool) {c : Fin N → κ} {y : Y}
    (hc : S.IsLegal y c) {g : 𝒜} (hg : ∀ j, S.res g (c j) = c j) {z z' : S.Fiber (S.mv l c y)}
    (hz : z'.1 = g • z.1) :
    ((S.moveFiberEquiv l hc).symm z').1 = g • ((S.moveFiberEquiv l hc).symm z).1 := by
  show S.mv (l.1, !l.2) c z'.1 = g • S.mv (l.1, !l.2) c z.1
  rw [hz, S.smul_move_of_res_eq _ ((hc.move l).of_grade_eq z.2) hg]

/-- Conjugation by a bijection `Φ` of fibres keeps the finite rank support group, when `Φ` and its
inverse commute with the group elements fixing a tuple `c`, and such an element fixes the second
class once it fixes the first. The new support is the old one together with `c`. -/
theorem permCongr_mem_finiteRankSupportSubgroup {y₁ y₂ : Y} (Φ : S.Fiber y₁ ≃ S.Fiber y₂)
    (c : Fin N → κ)
    (hΦ : ∀ g : 𝒜, (∀ j, S.res g (c j) = c j) → ∀ x x', x'.1 = g • x.1 →
      (Φ x').1 = g • (Φ x).1)
    (hΦ' : ∀ g : 𝒜, (∀ j, S.res g (c j) = c j) → ∀ x x', x'.1 = g • x.1 →
      (Φ.symm x').1 = g • (Φ.symm x).1)
    (hy : ∀ g : 𝒜, (∀ j, S.res g (c j) = c j) → g • y₁ = y₁ → g • y₂ = y₂)
    {γ : Equiv.Perm (S.Fiber y₂)} (hγ : γ ∈ S.finiteRankSupportSubgroup y₂) :
    Φ.symm.permCongr γ ∈ S.finiteRankSupportSubgroup y₁ := by
  obtain ⟨hγG, Z, hZ, hγZ⟩ := hγ
  have hGp : ∀ g ∈ S.Gp, ∀ j, S.res g (c j) = c j := fun g hg j => by
    rw [S.Gp_res g hg, AlgEquiv.one_apply]
  refine ⟨fun g hg x x' hx => ?_, Z ∪ range c,
    hZ.union (Matroid.isRkFinite_of_finite _ (finite_range c)), fun g hg x => ?_⟩
  · exact hΦ' g (hGp g hg) _ _ (hγG g hg _ _ (hΦ g (hGp g hg) x x' hx))
  · have hc : ∀ j, S.res g.val (c j) = c j := fun j => by exact hg (c j) (Or.inr ⟨j, rfl⟩)
    let g' : S.Stab y₂ := Stab.mk S g.val (hy _ hc g.val_smul_eq)
    have h1 : Φ (g • x) = g' • Φ x := Subtype.ext (hΦ _ hc x (g • x) rfl)
    have h2 : γ (g' • Φ x) = g' • γ (Φ x) := hγZ g' (fun t ht => hg t (Or.inl ht)) (Φ x)
    refine Subtype.ext ?_
    simp only [Equiv.permCongr_apply, Equiv.symm_symm, h1, h2]
    exact hΦ' _ hc (γ (Φ x)) _ rfl

variable (i : I) {y : Y} {b : Fin N → κ} (hb : S.IsLegal y b)

/-- Conjugation by the move bijection: an element `γ` of the finite rank support group at the moved
class becomes `x ↦ mv⁻¹ (γ (mv x))` on the fibre through `y`. -/
noncomputable def moveConj :
    S.finiteRankSupportSubgroup (S.mv (i, true) b y) ≃* S.finiteRankSupportSubgroup y where
  toFun γ := ⟨(S.moveFiberEquiv (i, true) hb).symm.permCongr γ,
    permCongr_mem_finiteRankSupportSubgroup (S.moveFiberEquiv (i, true) hb) b
      (fun _ hg _ _ hx => moveFiberEquiv_smul_of_res_eq _ hb hg hx)
      (fun _ hg _ _ hx => moveFiberEquiv_symm_smul_of_res_eq _ hb hg hx)
      (fun g hg e => by rw [S.smul_move_of_res_eq _ hb hg, e]) γ.2⟩
  invFun δ := ⟨(S.moveFiberEquiv (i, true) hb).permCongr δ,
    permCongr_mem_finiteRankSupportSubgroup (S.moveFiberEquiv (i, true) hb).symm b
      (fun _ hg _ _ hx => moveFiberEquiv_symm_smul_of_res_eq _ hb hg hx)
      (fun _ hg _ _ hx => moveFiberEquiv_smul_of_res_eq _ hb hg hx)
      (fun g hg e => by
        have h1 := S.smul_move_of_res_eq (i, !true) (hb.move (i, true)) hg
        rwa [e, S.move_not_move i true hb] at h1) δ.2⟩
  left_inv γ := Subtype.ext (Equiv.ext fun x => by simp [Equiv.permCongr_apply])
  right_inv δ := Subtype.ext (Equiv.ext fun x => by simp [Equiv.permCongr_apply])
  map_mul' γ δ := Subtype.ext (Equiv.ext fun x => by simp [Equiv.permCongr_apply])

theorem coe_moveConj_apply (γ : S.finiteRankSupportSubgroup (S.mv (i, true) b y)) (x : S.Fiber y) :
    (moveConj i hb γ : Equiv.Perm (S.Fiber y)) x =
      (S.moveFiberEquiv (i, true) hb).symm ((γ : Equiv.Perm _) (S.moveFiberEquiv (i, true) hb x)) :=
  rfl

/-- The defining identity of `moveConj`, pointwise on the fibre. -/
theorem moveConj_apply (γ : S.finiteRankSupportSubgroup (S.mv (i, true) b y)) (x : S.Fiber y) :
    S.mv (i, true) b ((moveConj i hb γ : Equiv.Perm (S.Fiber y)) x).1 =
      ((γ : Equiv.Perm _) (S.moveFiberEquiv (i, true) hb x)).1 :=
  congrArg Subtype.val ((S.moveFiberEquiv (i, true) hb).apply_symm_apply _)

local notation "𝕃" =>
  (S.defField (S.grade y) ⊔ IntermediateField.adjoin F (range b) : IntermediateField F κ)

/-- `moveConj` is equivariant for the automorphisms of `κ` over the defining field of `y` with `b`
adjoined, acting on both sides through restriction: a lift of such an automorphism to the
stabilizer of `y` fixes `b`, so it also fixes the moved class and commutes with the move. -/
theorem moveConj_smul (σ : κ ≃ₐ[𝕃] κ) (γ : S.finiteRankSupportSubgroup (S.mv (i, true) b y)) :
    moveConj i hb (letI := Words.algEquivActionOfLE (S.defField_mv (i, true) b y hb); σ • γ) =
      (letI := Words.algEquivActionOfLE (le_sup_left : S.defField (S.grade y) ≤ 𝕃);
        σ • moveConj i hb γ) := by
  obtain ⟨g, hg⟩ := S.exists_stab_smul_eq (y₀ := y)
    (Words.algEquivRestrictHom (le_sup_left : S.defField (S.grade y) ≤ 𝕃) σ)
  have hgσ : ∀ c, g • c = σ c := fun c => (hg c).trans (Words.algEquivRestrictHom_apply _ σ c)
  have hgb : ∀ j, S.res g.val (b j) = b j := fun j => (hgσ (b j)).trans (σ.commutes
    ⟨b j, (le_sup_right : IntermediateField.adjoin F (range b) ≤ 𝕃)
      (IntermediateField.subset_adjoin F _ ⟨j, rfl⟩)⟩)
  have hinv : ∀ j, S.res g.val⁻¹ (b j) = b j := fun j => by
    calc S.res g.val⁻¹ (b j) = S.res g.val⁻¹ (S.res g.val (b j)) := by rw [hgb]
      _ = b j := S.res_inv_apply _ _
  let g' : S.Stab (S.mv (i, true) b y) :=
    Stab.mk S g.val (by rw [S.smul_move_of_res_eq _ hb hgb, g.val_smul_eq])
  have e1 := Words.algEquivActionOfLE_smul_eq (S.defField_mv (i, true) b y hb) σ g' hgσ γ
  have e2 := Words.algEquivActionOfLE_smul_eq (le_sup_left : S.defField (S.grade y) ≤ 𝕃) σ g hgσ
    (moveConj i hb γ)
  refine (congrArg (moveConj i hb) e1).trans (Eq.trans ?_ e2.symm)
  refine Subtype.ext (Equiv.ext fun x => Subtype.ext ?_)
  have h1 : S.moveFiberEquiv (i, true) hb (g⁻¹ • x) = g'⁻¹ • S.moveFiberEquiv (i, true) hb x :=
    Subtype.ext (moveFiberEquiv_smul_of_res_eq (g := g.val⁻¹) (x := x) (x' := g⁻¹ • x) _ hb hinv
      rfl)
  rw [coe_moveConj_apply, finiteRankSupportSubgroup.smul_apply,
    finiteRankSupportSubgroup.smul_apply, coe_moveConj_apply, h1]
  refine moveFiberEquiv_symm_smul_of_res_eq (g := g.val)
    (z := (γ : Equiv.Perm _) (g'⁻¹ • S.moveFiberEquiv (i, true) hb x)) _ hb hgb ?_
  rfl

variable (p : ℕ) {i₀ : I} {j₀ : Fin N} {R : S.AdditiveFamily i₀ j₀} {M : ℕ} {sh : Words.Shape I M}
  {u : ∀ y₀ : Y, MvPolynomial (Fin (M * N)) (S.defField (S.grade y₀))}
  {h : ∀ y₀ : Y, (Fin (M * N) → κ) → κ → S.finiteRankSupportSubgroup y₀}

/-- The `M` blocks of length `N` of a tuple of length `M * N` are generic over `B` exactly when the
tuple is. -/
theorem isGenericFamilyOver_blocks_iff_tuple {B : Set κ} (α : Fin (M * N) → κ) :
    Words.IsGenericFamilyOver F B (fun i j => α (finProdFinEquiv (i, j))) ↔
      Words.IsGenericTupleOver F B α := by
  rw [Words.IsGenericFamilyOver]
  exact algebraicIndependent_equiv finProdFinEquiv

/-- The conjugated cover. Let `(u, h)` extend a conjugation stable shape equivariantly, and let
`b` be legal at `y`. Over the defining field of `y` with `b` adjoined, if `h y` is equivariant at
generic tuples and an additive cover `Θ` of `h` at the moved class becomes equivariant after
conjugation by the move, then the conjugated `Θ` is an additive cover of `h y`. -/
theorem isAdditiveCover_moveConj [IsAlgClosed κ] (hext : ExtendsEquivariantly S R sh u h)
    (hstab : Words.IsConjugationStable S R sh)
    (hinf : ¬ (AlgebraicIndependent.matroid 𝕃 κ).IsRkFinite univ)
    [MulDistribMulAction (κ ≃ₐ[𝕃] κ) (S.finiteRankSupportSubgroup y)]
    (hequi : ∀ (σ : κ ≃ₐ[𝕃] κ) α s, Words.IsGenericTupleOver 𝕃 ∅ α →
      σ • h y α s = h y (fun i => σ (α i)) (σ s))
    {e : ℕ} {Θ : (Fin e → κ) → S.finiteRankSupportSubgroup (S.mv (i, true) b y)}
    (hΘ : ∀ (σ : κ ≃ₐ[𝕃] κ) z, σ • moveConj i hb (Θ z) = moveConj i hb (Θ fun l => σ (z l)))
    (hc : IsAdditiveCover p 𝕃 (h (S.mv (i, true) b y)) Θ) :
    IsAdditiveCover p 𝕃 (h y) fun z => moveConj i hb (Θ z) := by
  -- the move conjugates `h` at the moved class into `h y` at a partner tuple
  have hconj : ∀ α α' : Fin (M * N) → κ,
      AlgebraicIndependent (S.defField (S.grade (S.mv (i, true) b y))) α →
      AlgebraicIndependent (S.defField (S.grade y)) α' →
      Words.ShapeConjugates S R sh i b y (fun i j => α (finProdFinEquiv (i, j)))
        (fun i j => α' (finProdFinEquiv (i, j))) →
      ∀ s, moveConj i hb (h (S.mv (i, true) b y) α s) = h y α' s := by
    intro α α' hα hα' hsc s
    refine Subtype.ext (Equiv.ext fun x => Subtype.ext (S.move_injective (i, true)
      (hb.of_grade_eq ((moveConj i hb _ : Equiv.Perm (S.Fiber y)) x).2)
      (hb.of_grade_eq ((h y α' s : Equiv.Perm (S.Fiber y)) x).2) ?_))
    rw [moveConj_apply, hext.gen _ α s _ hα, hext.gen y α' s x hα']
    exact hsc s x.1 x.2
  have hle : S.defField (S.grade (S.mv (i, true) b y)) ≤ 𝕃 := S.defField_mv _ _ _ hb
  have hL : (𝔸).IsRkFinite (𝕃 : Set κ) :=
    (((S.defField_fin _).union (Matroid.isRkFinite_of_finite _ (finite_range b))).closure).subset
      (Words.coe_sup_adjoin_subset_closure _ _)
  -- partners over every set of finite rank over `𝕃`, from conjugation stability over `𝕃 ∪ B`
  have hpart : ∀ B : Set κ, (AlgebraicIndependent.matroid 𝕃 κ).IsRkFinite B →
      (∀ α, Words.IsGenericTupleOver 𝕃 B α → ∃ α', Words.IsGenericTupleOver 𝕃 B α' ∧
        ∀ s, moveConj i hb (h (S.mv (i, true) b y) α s) = h y α' s) ∧
      (∀ α', Words.IsGenericTupleOver 𝕃 B α' → ∃ α, Words.IsGenericTupleOver 𝕃 B α ∧
        ∀ s, moveConj i hb (h (S.mv (i, true) b y) α s) = h y α' s) := by
    intro B hB
    have hB₀ : (𝔸).IsRkFinite ((𝕃 : Set κ) ∪ B) := by
      obtain ⟨J, hJ, hJfin⟩ := hB.exists_finite_isBasis'
      refine (hL.union (Matroid.isRkFinite_of_finite _ hJfin)).closure.subset ?_
      rw [← closure_intermediateField_eq 𝕃 J, hJ.closure_eq_closure, closure_intermediateField_eq]
      exact (𝔸).subset_closure _ (subset_univ _)
    obtain ⟨h1, h2⟩ := hstab _ hB₀ y
      (fun x hx => Or.inl ((le_sup_left : S.defField (S.grade y) ≤ 𝕃) hx)) i b hb
      (fun _ ⟨j, hj⟩ => Or.inl ((le_sup_right : IntermediateField.adjoin F (range b) ≤ 𝕃)
        (IntermediateField.subset_adjoin F _ ⟨j, hj⟩)))
    have conv : ∀ α : Fin (M * N) → κ, Words.IsGenericTupleOver 𝕃 B α ↔
        Words.IsGenericFamilyOver F ((𝕃 : Set κ) ∪ B) fun i j => α (finProdFinEquiv (i, j)) :=
      fun α => (isGenericTupleOver_iff_union 𝕃).trans (isGenericFamilyOver_blocks_iff_tuple α).symm
    have hind : ∀ α : Fin (M * N) → κ, Words.IsGenericTupleOver 𝕃 B α →
        AlgebraicIndependent (S.defField (S.grade (S.mv (i, true) b y))) α ∧
          AlgebraicIndependent (S.defField (S.grade y)) α := fun α hα => by
      have h0 := (isGenericTupleOver_iff_union 𝕃).1 hα
      exact ⟨(Words.isGenericTupleOver_intermediateField_iff _).1
        (h0.mono fun x hx => Or.inl (hle hx)), (Words.isGenericTupleOver_intermediateField_iff _).1
        (h0.mono fun x hx => Or.inl ((le_sup_left : S.defField (S.grade y) ≤ 𝕃) hx))⟩
    have hsurj : ∀ β : Fin M → Fin N → κ,
        ∃ α : Fin (M * N) → κ, (fun i j => α (finProdFinEquiv (i, j))) = β := fun β =>
      ⟨fun k => β (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2, by
        funext i j; simp⟩
    refine ⟨fun α hα => ?_, fun α' hα' => ?_⟩
    · obtain ⟨β, hβ, hsc⟩ := h1 _ ((conv α).1 hα)
      obtain ⟨α', rfl⟩ := hsurj β
      have hα' := (conv α').2 hβ
      exact ⟨α', hα', hconj α α' (hind α hα).1 (hind α' hα').2 hsc⟩
    · obtain ⟨β, hβ, hsc⟩ := h2 _ ((conv α').1 hα')
      obtain ⟨α, rfl⟩ := hsurj β
      have hα := (conv α).2 hβ
      exact ⟨α, hα, hconj α α' (hind α hα).1 (hind α' hα').2 hsc⟩
  exact IsAdditiveCover.map_mulEquiv_of_partner p hinf (moveConj i hb) hequi hΘ
    (fun B hB => (hpart B hB).2)
    (hpart ∅ (Matroid.isRkFinite_of_finite _ finite_empty)).1 hc

end Singularity.Charts.Letter
