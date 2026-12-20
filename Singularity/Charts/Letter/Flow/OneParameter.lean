/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.Additive.AdditiveCover
import Singularity.Charts.Letter.Additive.CoverGraph
import Singularity.Charts.Letter.Additive.IdentityComponent
import Singularity.Charts.Letter.Flow.Construct
import Singularity.Charts.Letter.Flow.MoveConjugate
import Singularity.Charts.Letter.Words

/-!
# One parameter flows of words: the statement of block B3.4a

Block B3.4a of round R1 of Statement C (issue #1435). This file proves
`ExistsOneParameterFlowOfWords`.

* `isCharacterConjugate_flowOfWords`: legal moves conjugate the flow of words along characters.
* `existsOneParameterFlowOfWords`: the statement of block B3.4a.

Fix a legal tuple `b` at `y` and work over the defining field of `y` with `b` adjoined. There the
value word at the constants of `y` is an additive cover of `h y`, and so is the value word at the
moved class, conjugated by the move. The identity component of the graph of these two covers is
the common zero locus of `e` characters of one degree. It lies in the graph, and on the fibre of
`y` the graph says that the move conjugates the flow at the right block into the flow at the left
block.

For the statement, a balanced, good and conjugation stable shape comes from
`existsBalancedCommutingShape` and an extension from the supply. The constants come from
`existsAdditiveCover` at one class, read through the constants of that class, and the cover moves
to every class.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Set Polynomial

namespace Singularity.Charts.Letter

universe u w x

variable {F κ : Type u} [Field F] [Field κ] [Algebra F κ] {𝒜 Y Ξ I : Type*} [Group 𝒜]
  [MulAction 𝒜 Y] [MulAction 𝒜 Ξ] {N n : ℕ} {S : Words.MoveSystem F κ 𝒜 Y Ξ I N n} {i₀ : I}
  {j₀ : Fin N} {R : S.AdditiveFamily i₀ j₀} {M : ℕ} {sh : Words.Shape I M}
  {u : ∀ y₀ : Y, MvPolynomial (Fin (M * N)) (S.defField (S.grade y₀))}
  {h : ∀ y₀ : Y, (Fin (M * N) → κ) → κ → S.finiteRankSupportSubgroup y₀}
  {k₀ : Type*} [Field k₀] {ι : ∀ y : Y, k₀ →+* S.defField (S.grade y)} {e : ℕ}
  {α : Fin e → Fin (M * N) → k₀}

variable (hext : ExtendsEquivariantly S R sh u h) (hgood : Words.IsGoodShape S R sh)
  (hne : ∀ y j, MvPolynomial.aeval (Words.flowConstants S ι α y j) (u y) ≠ 0)

include hext hgood hne in
/-- Over a field `E'` containing the defining field of `y`, the automorphisms act on the value
word at the constants of `y` only through the parameters. -/
theorem smul_valueWord_flowConstants {y : Y} {E' : IntermediateField F κ}
    (hle : S.defField (S.grade y) ≤ E') (σ : κ ≃ₐ[E'] κ) (z : Fin e → κ) :
    (letI := Words.algEquivActionOfLE hle;
      σ • valueWord (h y) (fun _ => 1) (Words.flowConstants S ι α y) z) =
      valueWord (h y) (fun _ => 1) (Words.flowConstants S ι α y) fun l => σ (z l) := by
  change Words.algEquivRestrictHom hle σ •
      valueWord (h y) (fun _ => 1) (Words.flowConstants S ι α y) z = _
  rw [(hext.isWordFamily hgood y).smul_valueWord _ _ _ (hne y) z]
  simp only [Words.algEquivRestrictHom_apply]
  congr 1
  funext j i
  exact σ.commutes ⟨_, hle (ι y (α j i)).2⟩

variable [IsAlgClosed κ] (p : ℕ) [Fact p.Prime] [CharP κ p]
  (hinf : ¬ (AlgebraicIndependent.matroid F κ).IsRkFinite univ)
  (hstab : Words.IsConjugationStable S R sh)
  (hc : ∀ y, IsAdditiveCover p (S.defField (S.grade y)) (h y)
    (valueWord (h y) (fun _ => 1) (Words.flowConstants S ι α y)))

section Move

variable (i : I) {y : Y} {b : Fin N → κ} (hb : S.IsLegal y b)

local notation "𝕃" =>
  (S.defField (S.grade y) ⊔ IntermediateField.adjoin F (range b) : IntermediateField F κ)

include hext hgood hne hinf hstab hc in
/-- The graph of the cover at `y` and the conjugated cover at the moved class, over the defining
field of `y` with `b` adjoined. On the common zero locus of `e` characters of one degree, with
invertible top matrices, the move conjugates the value word at the left block into the value word
at the right block. -/
theorem exists_characters_moveConj_valueWord :
    ∃ (D : ℕ) (ψ : Fin e → Fin e ⊕ Fin e → κ[X]) (A B : Matrix (Fin e) (Fin e) κ),
      (∀ l j, CoeffsMem (𝕃 : Set κ) (ψ l j)) ∧ IsUnit A ∧ IsUnit B ∧
      (∀ l j, (ψ l j).natDegree ≤ D) ∧
      (∀ l j, (ψ l (.inl j)).coeff D = A l j ^ p ^ D ∧ (ψ l (.inr j)).coeff D = B l j ^ p ^ D) ∧
      ∀ z : Fin e ⊕ Fin e → κ, (∀ l, characterEval p (ψ l) z = 0) →
        moveConj i hb (valueWord (h (S.mv (i, true) b y)) (fun _ => 1)
          (Words.flowConstants S ι α (S.mv (i, true) b y)) fun l => z (.inl l)) =
        valueWord (h y) (fun _ => 1) (Words.flowConstants S ι α y) fun l => z (.inr l) := by
  have hle : S.defField (S.grade y) ≤ 𝕃 := le_sup_left
  have hle' : S.defField (S.grade (S.mv (i, true) b y)) ≤ 𝕃 := S.defField_mv (i, true) b y hb
  have h𝕃 : (AlgebraicIndependent.matroid F κ).IsRkFinite (𝕃 : Set κ) :=
    (((S.defField_fin _).union (Matroid.isRkFinite_of_finite _ (finite_range b))).closure).subset
      (Words.coe_sup_adjoin_subset_closure _ _)
  have hinf𝕃 := S.not_isRkFinite_univ_sup_adjoin hinf y b
  -- generic tuples over `𝕃` are generic over the defining field of `y`
  have hgen : ∀ a : Fin (M * N) → κ, Words.IsGenericTupleOver 𝕃 ∅ a →
      Words.IsGenericTupleOver (S.defField (S.grade y)) ∅ a := fun a ha =>
    (isGenericTupleOver_iff_union _).2 (((isGenericTupleOver_iff_union 𝕃).1 ha).mono
      (union_subset_union_left ∅ fun x hx => hle hx))
  let := Words.algEquivActionOfLE hle
  have hequi : ∀ (σ : κ ≃ₐ[𝕃] κ) a s, Words.IsGenericTupleOver 𝕃 ∅ a →
      σ • h y a s = h y (fun i => σ (a i)) (σ s) := fun σ a s ha =>
    (hext.smul_eq (Words.algEquivRestrictHom hle σ) a s
      (aeval_ne_zero_of_isGenericTupleOver (hext.ne y) (hgen a ha)))
  -- the two covers over `𝕃`
  have hcy : IsAdditiveCover p 𝕃 (h y) (valueWord (h y) (fun _ => 1)
      (Words.flowConstants S ι α y)) :=
    IsAdditiveCover.of_le (p := p) (hle := hle)
      (hfin := (Dimension.isRkFinite_intermediateField_iff (S.defField_fin _)).2 h𝕃)
      (hinf := Words.not_isRkFinite_univ_intermediateField _ (S.defField_fin _) hinf)
      (hF := S.hasBoundedSupport_algEquiv y) (hu := hext.isWordFamily hgood y) (hc y)
  have hcm : IsAdditiveCover p 𝕃 (h (S.mv (i, true) b y))
      (valueWord (h (S.mv (i, true) b y)) (fun _ => 1)
        (Words.flowConstants S ι α (S.mv (i, true) b y))) :=
    IsAdditiveCover.of_le (p := p) (hle := hle')
      (hfin := (Dimension.isRkFinite_intermediateField_iff (S.defField_fin _)).2 h𝕃)
      (hinf := Words.not_isRkFinite_univ_intermediateField _ (S.defField_fin _) hinf)
      (hF := S.hasBoundedSupport_algEquiv _) (hu := hext.isWordFamily hgood _)
      (hc (S.mv (i, true) b y))
  have hΘ' : ∀ (σ : κ ≃ₐ[𝕃] κ) z, σ • moveConj i hb (valueWord (h (S.mv (i, true) b y))
      (fun _ => 1) (Words.flowConstants S ι α (S.mv (i, true) b y)) z) =
      moveConj i hb (valueWord (h (S.mv (i, true) b y)) (fun _ => 1)
        (Words.flowConstants S ι α (S.mv (i, true) b y)) fun l => σ (z l)) := fun σ z =>
    (moveConj_smul i hb σ _).symm.trans
      (congrArg (moveConj i hb) (smul_valueWord_flowConstants hext hgood hne hle' σ z))
  have hc' := isAdditiveCover_moveConj (i := i) (hb := hb) (p := p) hext hstab hinf𝕃 hequi hΘ' hcm
  -- the graph of the two covers
  let f : Multiplicative (Fin e ⊕ Fin e → κ) →* S.finiteRankSupportSubgroup y :=
    MonoidHom.mk' (fun z => moveConj i hb (valueWord (h (S.mv (i, true) b y)) (fun _ => 1)
      (Words.flowConstants S ι α (S.mv (i, true) b y)) fun l => z.toAdd (.inl l)))
      fun z z' => hc'.map_add (fun l => z.toAdd (.inl l)) fun l => z'.toAdd (.inl l)
  let g : Multiplicative (Fin e ⊕ Fin e → κ) →* S.finiteRankSupportSubgroup y :=
    MonoidHom.mk' (fun z => valueWord (h y) (fun _ => 1) (Words.flowConstants S ι α y)
      fun l => z.toAdd (.inr l))
      fun z z' => hcy.map_add (fun l => z.toAdd (.inr l)) fun l => z'.toAdd (.inr l)
  obtain ⟨ψ, D, A, B, hψ, hA, hB, hdeg, htop, hzero⟩ :=
    exists_identityComponent_zeroLocus_common_degree p hinf𝕃 hequi
      (fun a ha => (hext.isWordFamily hgood y).map_add a (hgen a ha))
      (fun σ z => smul_valueWord_flowConstants hext hgood hne hle σ z) hΘ' hcy hc'
      (MonoidHom.eqLocus f g) fun z => Iff.rfl
  refine ⟨D, ψ, A, B, fun l j m => ?_, hA, hB, hdeg, htop, fun z hz =>
    identityComponent_le (MonoidHom.eqLocus f g) ((hzero z).1 hz)⟩
  obtain ⟨x, hx⟩ := hψ l j m
  rw [← hx]
  exact x.2

include hext hgood hne hinf hstab hc hb in
/-- A legal move conjugates the flow at the right block into the flow at the left block on the
common zero locus of the characters, at each class of the fibre of `y`. -/
theorem exists_characters_flowOfWords (hι : Words.ConstantsCompatible S ι) :
    ∃ (D : ℕ) (ψ : Fin e → Fin e ⊕ Fin e → κ[X]) (A B : Matrix (Fin e) (Fin e) κ),
      (∀ l j, CoeffsMem (𝕃 : Set κ) (ψ l j)) ∧ IsUnit A ∧ IsUnit B ∧
      (∀ l j, (ψ l j).natDegree ≤ D) ∧
      (∀ l j, (ψ l (.inl j)).coeff D = A l j ^ p ^ D ∧ (ψ l (.inr j)).coeff D = B l j ^ p ^ D) ∧
      ∀ z : Fin e ⊕ Fin e → κ, (∀ l, characterEval p (ψ l) z = 0) →
        ∀ y', S.grade y' = S.grade y →
          S.mv (i, true) b (flowOfWords ι h α (fun l => z (.inr l)) y') =
            flowOfWords ι h α (fun l => z (.inl l)) (S.mv (i, true) b y') := by
  obtain ⟨D, ψ, A, B, hψ, hA, hB, hdeg, htop, hgraph⟩ :=
    exists_characters_moveConj_valueWord hext hgood hne p hinf hstab hc i hb
  refine ⟨D, ψ, A, B, hψ, hA, hB, hdeg, htop, fun z hz y' hy' => ?_⟩
  have h1 : flowOfWords ι h α (fun l => z (.inr l)) y' =
      ((moveConj i hb (valueWord (h (S.mv (i, true) b y)) (fun _ => 1)
        (Words.flowConstants S ι α (S.mv (i, true) b y)) fun l => z (.inl l)) :
          Equiv.Perm (S.Fiber y)) ⟨y', hy'⟩).1 := by
    rw [hgraph z hz]
    exact flowOfWords_apply_fiber hext hι hne _ (⟨y', hy'⟩ : S.Fiber y)
  rw [h1]
  exact (moveConj_apply i hb _ ⟨y', hy'⟩).trans
    (flowOfWords_apply_fiber hext hι hne _ (S.moveFiberEquiv (i, true) hb ⟨y', hy'⟩)).symm

end Move

include hext hgood hne hinf hstab hc in
/-- **Character conjugation of the flow.** Each legal move conjugates the flow of words along the
common zero locus of `e` characters over the defining field with the parameters adjoined. -/
theorem isCharacterConjugate_flowOfWords (hι : Words.ConstantsCompatible S ι) :
    Words.IsCharacterConjugate S p (flowOfWords ι h α) := fun i _ _ hb =>
  exists_characters_flowOfWords hext hgood hne p hinf hstab hc i hb hι

/-- **B3.4a.** For a connected nilpotent system with composable moves and compatible integer
constants, every predicate that the supply of extensions satisfies is satisfied by an extension
with a one parameter flow of words that legal moves conjugate along characters. -/
theorem existsOneParameterFlowOfWords : ExistsOneParameterFlowOfWords.{u, w, x} := by
  intro F κ 𝒜 Y Ξ I _ _ _ _ p _ _ _ _ _ _ N n S k₀ _ _ ι hι hinf hG hN i₀ j₀ R X hX
  obtain ⟨M, sh, hbal, hgood, hstab⟩ :=
    existsBalancedCommutingShape F κ 𝒜 Y Ξ I N n S hinf hG hN i₀ j₀ R
  obtain ⟨u, h, hext, hXuh⟩ := hX M sh hbal hgood
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  let : Algebra k₀ (S.defField (S.grade y₀)) := (ι y₀).toAlgebra
  obtain ⟨e, α, he, hne₀, hc₀⟩ := existsAdditiveCover k₀ (S.defField (S.grade y₀)) κ p
    (Words.not_isRkFinite_univ_intermediateField _ (S.defField_fin _) hinf)
    (S.finiteRankSupportSubgroup y₀) n (S.hasBoundedSupport_algEquiv y₀) (M * N) (u y₀) (h y₀)
    (hext.isWordFamily hgood y₀)
  have hne : ∀ y j, MvPolynomial.aeval (Words.flowConstants S ι α y j) (u y) ≠ 0 := by
    intro y j
    obtain ⟨g, rfl⟩ := S.trans y₀ y
    have hfc : (fun i => S.res g (Words.flowConstants S ι α y₀ j i)) =
        Words.flowConstants S ι α (g • y₀) j := funext fun i => hι g y₀ (α j i)
    rw [← hfc]
    exact hext.u_smul g y₀ (Words.flowConstants S ι α y₀ j) (hne₀ j)
  have hc := isAdditiveCover_flowConstants hext hι hne p (y₀ := y₀) hc₀
  exact ⟨M, sh, u, h, hext, e, α, flowOfWords ι h α, hXuh, he,
    isFlowOfWords_flowOfWords hext hι hne p hinf hgood hc,
    isCharacterConjugate_flowOfWords hext hgood hne p hinf hstab hc hι⟩

end Singularity.Charts.Letter
