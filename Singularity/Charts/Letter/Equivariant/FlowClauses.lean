/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.Equivariant.CharacterSystem
import Singularity.Charts.Letter.Equivariant.IntegralLift
import Singularity.Charts.Letter.Flow.Defs
import Singularity.Charts.Letter.NearFold
import Singularity.Charts.Tower.PushMoves

/-!
# The clauses of a flow of words on points

Block B3.5b of round R1 of Statement C (issue #1435). Let `S` be a move system on the classes of
points of `K` over `k` attached to the Gauss families of isometric families `FF t`, and let `ΘY`
be a flow of value words on the classes. A Henselian point action `Θ` that folds one-parameter
letters whose classes move by the words moves the class of a point by `ΘY` at the residues. Once
the class of `Θ.act P s` is `ΘY` at the residues of `s`, the clauses of the flow on classes give
the pushed-action clauses of `Θ` on points: additivity up to nearness, a parameter that moves
each point away, commutation with the moves of graded-trivial families, and conjugation of the
moves on the small zero locus of a bounded normalized twist system.

## Main results

* `Words.IsFlowOfWords.apply_mv_eq`: the flow commutes with the legal moves `(i, b)` in both
  directions when `(i, true)` keeps the graded data.
* `mkPointClassOver_act_of_fold`: the class of a fold of letters is the flow at the residues.
* `isNearAdditive_of_flow`, `exists_not_isNear_act_of_flow`: additivity and a moving parameter.
* `IsAttachedSystem.isLegal_of_isTransformedEmbedding`: the residues of a transformed embedding
  are legal at the class of its source.
* `IsAttachedSystem.mv_mkPointClassOver_of_moves`: a move of points is the move of classes.
* `commutesWithMovesUpToNear_of_flow`: commutation with the moves of a graded-trivial family.
* `conjugatesMovesOnZeroLocus_of_flow`: conjugation of the moves on the small zero locus.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Set MvPolynomial

universe u

namespace Singularity.Words

variable {F κ 𝒜 Y Ξ I : Type*} [Field F] [Field κ] [Algebra F κ] [Group 𝒜] [MulAction 𝒜 Y]
  [MulAction 𝒜 Ξ] {N n : ℕ} {S : MoveSystem F κ 𝒜 Y Ξ I N n} {i₀ : I} {j₀ : Fin N}
  {R : S.AdditiveFamily i₀ j₀} {k₀ : Type*} [Field k₀] {ι : ∀ y : Y, k₀ →+* S.defField (S.grade y)}
  {M : ℕ} {u : ∀ y : Y, MvPolynomial (Fin (M * N)) (S.defField (S.grade y))}
  {h : ∀ y : Y, (Fin (M * N) → κ) → κ → S.finiteRankSupportSubgroup y} {e : ℕ}
  {α : Fin e → Fin (M * N) → k₀} {Θ : (Fin e → κ) → Y → Y}

/-- **EQ5.7, classes.** If the move `(i, true)` keeps the graded data, a flow of words commutes
with the legal move `(i, b)` in both directions. For `b = false`, the move `(i, false)` by `c`
is undone by `(i, true)` by `c`, which commutes with the flow, and `c` stays legal along the flow
since the flow keeps the graded data. -/
theorem IsFlowOfWords.apply_mv_eq (hΘ : IsFlowOfWords S R ι u h α Θ) {i : I}
    (hi : S.MovePreservesIndex i) (b : Bool) {y : Y} {c : Fin N → κ} (hc : S.IsLegal y c)
    (z : Fin e → κ) : Θ z (S.mv (i, b) c y) = S.mv (i, b) c (Θ z y) := by
  cases b
  · have hc' : S.IsLegal (S.mv (i, false) c y) c := S.legal_mv _ c y hc
    have hc'' : S.IsLegal (Θ z (S.mv (i, false) c y)) c := by
      unfold MoveSystem.IsLegal
      rw [hΘ.grade_apply]
      exact hc'
    have hy : S.mv (i, true) c (S.mv (i, false) c y) = y := S.mv_inv i false c y hc
    calc Θ z (S.mv (i, false) c y)
        = S.mv (i, false) c (S.mv (i, true) c (Θ z (S.mv (i, false) c y))) :=
          (S.mv_inv i true c (Θ z (S.mv (i, false) c y)) hc'').symm
      _ = S.mv (i, false) c (Θ z (S.mv (i, true) c (S.mv (i, false) c y))) := by
          rw [hΘ.mv_comm i hi c _ hc' z]
      _ = S.mv (i, false) c (Θ z y) := by rw [hy]
  · exact hΘ.mv_comm i hi c y hc z

end Singularity.Words

namespace Singularity.Charts.Letter

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {K : IntermediateField k (HahnSeries ℝ κ)} {I : Type*} {N n e : ℕ}
  {S : Words.MoveSystem k κ (isometricAut k κ) (PointClassOver K) (GradedEmbedding K) I N n}
  {ΘY : (Fin e → κ) → PointClassOver K → PointClassOver K} {Θ : HenselianPointAction K e}

/-! ### The class of a fold -/

/-- **EQ5.5.** Let `Θ` fold one-parameter letters `ℓ j` whose classes move by `h` at the
constants `α` read at the class and at the residue of the parameter. Then the class of
`Θ.act P s` is the flow of value words at the residues of `s`. The constants are read through
the graded data, on which compatible constants depend only; the fold is then the ordered
product of the `h`, which is the value word. -/
theorem mkPointClassOver_act_of_fold {i₀ : I} {j₀ : Fin N} {R : S.AdditiveFamily i₀ j₀}
    {M : ℕ} {sh : List (Words.ShapeLetter I (Fin M))}
    {u : ∀ y : PointClassOver K, MvPolynomial (Fin (M * N)) (S.defField (S.grade y))}
    {h : ∀ y : PointClassOver K, (Fin (M * N) → κ) → κ → S.finiteRankSupportSubgroup y}
    {k₀ : Type*} [Field k₀] {ι : ∀ y : PointClassOver K, k₀ →+* S.defField (S.grade y)}
    {α : Fin e → Fin (M * N) → k₀} (hE : ExtendsEquivariantly S R sh u h)
    (hι : Words.ConstantsCompatible S ι) (hflow : Words.IsFlowOfWords S R ι u h α ΘY)
    (ℓ : Fin e → HenselianPointAction K 1)
    (hfold : ∀ P s, IsPt P → (∀ i, absVal (s i) ≤ 1) →
      Θ.act P s = (List.finRange e).foldr (fun i Q => (ℓ i).act Q ![s i]) P)
    (hlet : ∀ j P (hP : IsPt P) (s : HahnSeries ℝ κ), absVal s ≤ 1 → ∃ hQ,
      ((h (mkPointClassOver ⟨P, hP⟩) (Words.flowConstants S ι α (mkPointClassOver ⟨P, hP⟩) j)
        (residue s)).1 ⟨mkPointClassOver ⟨P, hP⟩, rfl⟩).1 =
          mkPointClassOver ⟨(ℓ j).act P ![s], hQ⟩)
    {P : K →ₐ[k] HahnSeries ℝ κ} (hP : IsPt P) {s : Fin e → HahnSeries ℝ κ}
    (hs : ∀ i, absVal (s i) ≤ 1) :
    mkPointClassOver ⟨Θ.act P s, Θ.isPt_act hP hs⟩ =
      ΘY (residue ∘ s) (mkPointClassOver ⟨P, hP⟩) := by
  classical
  -- The constants as a function of the graded data.
  obtain ⟨β, hβ⟩ : ∃ β : GradedEmbedding K → Fin e → Fin (M * N) → κ,
      ∀ y, β (S.grade y) = Words.flowConstants S ι α y := by
    refine ⟨fun ξ => if hξ : ∃ y, S.grade y = ξ then Words.flowConstants S ι α hξ.choose else 0,
      fun y => ?_⟩
    have hξ : ∃ y', S.grade y' = S.grade y := ⟨y, rfl⟩
    dsimp only
    rw [dite_eq_left hξ]
    funext j i
    exact hι.coe_eq_of_grade_eq hξ.choose_spec (α j i)
  let φ : Fin e → pointsOver K → pointsOver K := fun j x =>
    ⟨(ℓ j).act x.1 ![s j], (ℓ j).isPt_act x.2 fun i => by rw [Matrix.cons_val_fin_one]; exact hs j⟩
  have hφ : ∀ j x, mkPointClassOver (φ j x) = ((h (mkPointClassOver x)
      (β (S.grade (mkPointClassOver x)) j) ((residue ∘ s) j) :
        Equiv.Perm (S.Fiber (mkPointClassOver x))) ⟨mkPointClassOver x, rfl⟩).1 := by
    intro j x
    obtain ⟨hQ, hQe⟩ := hlet j x.1 x.2 (s j) (hs j)
    rw [hβ]
    exact hQe.symm
  have hfx : ∀ (l : List (Fin e)) (x : pointsOver K),
      (l.foldr φ x).1 = l.foldr (fun i Q => (ℓ i).act Q ![s i]) x.1 := by
    intro l x
    induction l with
    | nil => rfl
    | cons j l ih => exact congrArg (fun Q => (ℓ j).act Q ![s j]) ih
  have hw : ∀ y z, valueWord (h y) (fun _ => 1) (Words.flowConstants S ι α y) z =
      ((List.finRange e).map fun j => h y (Words.flowConstants S ι α y j) (z j)).prod :=
    fun y z => by simp [valueWord, List.ofFn_eq_map]
  set x : pointsOver K := ⟨P, hP⟩
  have hx := map_foldr_eq_prod_apply hE mkPointClassOver φ β (residue ∘ s)
    (fun y j => by rw [hβ]; exact hflow.ne_zero y j) hφ (List.finRange e) (mkPointClassOver x) x rfl
  rw [hβ] at hx
  have hΘx : (⟨Θ.act P s, Θ.isPt_act hP hs⟩ : pointsOver K) = (List.finRange e).foldr φ x :=
    Subtype.ext ((hfold P s hP hs).trans (hfx _ x).symm)
  rw [hΘx, hx, hflow.apply_eq, hw]

/-! ### Clauses at one point -/

section Point

variable (hcls : ∀ P (hP : IsPt P) s (hs : ∀ i, absVal (s i) ≤ 1),
  mkPointClassOver ⟨Θ.act P s, Θ.isPt_act hP hs⟩ = ΘY (residue ∘ s) (mkPointClassOver ⟨P, hP⟩))
include hcls

/-- **EQ5.6, additivity.** If the class of `Θ.act P s` is the flow at the residues of `s`, then
`Θ` is additive up to nearness: the flow is additive and the residue is additive. -/
theorem isNearAdditive_of_flow (hadd : ∀ z z' y, ΘY (z + z') y = ΘY z (ΘY z' y)) :
    IsNearAdditive Θ := by
  intro P s s' hP hs hs'
  have hss' : ∀ i, absVal ((s + s') i) ≤ 1 := fun i =>
    (Valuation.map_add _ (s i) (s' i)).trans (max_le (hs i) (hs' i))
  refine (mkPointClassOver_eq_iff (P := ⟨_, Θ.isPt_act (Θ.isPt_act hP hs) hs'⟩)
    (Q := ⟨_, Θ.isPt_act hP hss'⟩)).1 ?_
  rw [hcls _ (Θ.isPt_act hP hs) s' hs', hcls P hP s hs, hcls P hP (s + s') hss', ← hadd]
  congr 1
  funext i
  show residue (s' i) + residue (s i) = residue (s i + s' i)
  rw [residue_add, add_comm]

/-- **EQ5.6, a moving parameter.** If the class of `Θ.act P s` is the flow at the residues of
`s` and the flow moves every class, then some constant parameter moves each point to a point
not near it. -/
theorem exists_not_isNear_act_of_flow (hne : ∀ y, ∃ z, ΘY z y ≠ y)
    (P : K →ₐ[k] HahnSeries ℝ κ) (hP : IsPt P) : ∃ s : Fin e → HahnSeries ℝ κ,
      (∀ i, absVal (s i) ≤ 1) ∧ ¬ Charts.IsNear K (P : K →+* HahnSeries ℝ κ) (Θ.act P s) := by
  obtain ⟨z, hz⟩ := hne (mkPointClassOver ⟨P, hP⟩)
  let s : Fin e → HahnSeries ℝ κ := fun i => HahnSeries.C (z i)
  have hs : ∀ i, absVal (s i) ≤ 1 := fun i => absVal_C_le_one _
  have hr : residue ∘ s = z := funext fun i => residue_C _
  refine ⟨s, hs, fun hn => hz ?_⟩
  have h1 := hcls P hP s hs
  rw [hr] at h1
  rw [← h1]
  exact ((mkPointClassOver_eq_iff (P := ⟨P, hP⟩) (Q := ⟨_, Θ.isPt_act hP hs⟩)).2 hn).symm

end Point

/-! ### Moves of points and moves of classes -/

variable {a : Fin N → HahnSeries ℝ κ} {FF : I → Bridge.IsometricFamily K a}

/-- **EQ5.7, legality.** In an attached system, the residues of the tuple of a transformed
embedding are legal at the class of its source: they are algebraically independent over the
residues of the source, which generate the defining field there. -/
theorem IsAttachedSystem.isLegal_of_isTransformedEmbedding
    {E : I → IntermediateField k (HahnSeries ℝ κ)} {T : ∀ i, GaussFamily (E i) K N}
    (hS : IsAttachedSystem T S) {t : I} {b : Bool}
    {a' : Fin N → HahnSeries ℝ κ} {Q Q' : K →ₐ[k] HahnSeries ℝ κ} (hQ : IsPt Q)
    (h : (T t).IsTransformedEmbedding b a' Q Q') :
    S.IsLegal (mkPointClassOver ⟨Q, hQ⟩) fun j => residue (a' j) := by
  have hD : IntermediateField.adjoin k (residueFieldImage Q) =
      S.defField (S.grade (mkPointClassOver ⟨Q, hQ⟩)) := by
    rw [← hS.2.1 ⟨Q, hQ⟩]
    exact IntermediateField.adjoin_self k _
  have hind := h.algebraicIndependent_left
  rwa [hD] at hind

/-- **EQ5.7, moves.** In a large model with `K` finitely generated, a move of a point by `a` is
the move of its class by the residues of `a`: the move is a transformed embedding, so the class
moves to the class of a transformed embedding, which is near the move. -/
theorem IsAttachedSystem.mv_mkPointClassOver_of_moves (hL : IsLarge k κ) (hK : K.FG)
    (ha : IsGaussTuple K a 1) (hS : IsAttachedSystem (fun t => (FF t).toGaussFamily ha) S) {t : I}
    {b : Bool} {P Q : K →ₐ[k] HahnSeries ℝ κ} (hP : IsPt P) (h : (FF t).Moves b a P Q) :
    S.mv (t, b) (fun j => residue (a j)) (mkPointClassOver ⟨P, hP⟩) =
      mkPointClassOver ⟨Q, h.isPt⟩ := by
  have hT := (Bridge.IsometricFamily.toGaussFamily_isTransformedEmbedding_iff (FF t) ha hL hK).2 h
  obtain ⟨Q', hQ', hmv⟩ := hS.2.2.2.2 t b ⟨P, hP⟩ a hT.absVal_le_one
    (hS.isLegal_of_isTransformedEmbedding hP hT)
  rw [hmv, mkPointClassOver_eq_iff]
  exact hQ'.isNear hT (IsNear.refl _) fun _ => rfl

section Moves

variable (hcls : ∀ P (hP : IsPt P) s (hs : ∀ i, absVal (s i) ≤ 1),
  mkPointClassOver ⟨Θ.act P s, Θ.isPt_act hP hs⟩ = ΘY (residue ∘ s) (mkPointClassOver ⟨P, hP⟩))
include hcls

/-- **EQ5.7.** If the class of `Θ.act P s` is a flow of words at the residues of `s`, then `Θ`
commutes up to nearness with the moves of every graded-trivial `FF t`: both moves are moves of
classes by the residues of `a`, and the flow commutes with them. -/
theorem commutesWithMovesUpToNear_of_flow (hL : IsLarge k κ) (hK : K.FG)
    (ha : IsGaussTuple K a 1) (hS : IsAttachedSystem (fun t => (FF t).toGaussFamily ha) S)
    {i₀ : I} {j₀ : Fin N} {R : S.AdditiveFamily i₀ j₀} {k₀ : Type*} [Field k₀]
    {ι : ∀ y : PointClassOver K, k₀ →+* S.defField (S.grade y)} {M : ℕ}
    {u : ∀ y : PointClassOver K, MvPolynomial (Fin (M * N)) (S.defField (S.grade y))}
    {h : ∀ y : PointClassOver K, (Fin (M * N) → κ) → κ → S.finiteRankSupportSubgroup y}
    {α : Fin e → Fin (M * N) → k₀} (hflow : Words.IsFlowOfWords S R ι u h α ΘY) {t : I}
    (ht : (FF t).IsGradedTrivial) : CommutesWithMovesUpToNear (FF t) Θ := by
  intro P s hP hs b Q₁ Q₂ h₁ h₂
  have hleg := hS.isLegal_of_isTransformedEmbedding hP
    ((Bridge.IsometricFamily.toGaussFamily_isTransformedEmbedding_iff (FF t) ha hL hK).2 h₁)
  refine (mkPointClassOver_eq_iff (P := ⟨_, Θ.isPt_act h₁.isPt hs⟩) (Q := ⟨Q₂, h₂.isPt⟩)).1 ?_
  rw [hcls _ h₁.isPt s hs, ← hS.mv_mkPointClassOver_of_moves hL hK ha hP h₁,
    hflow.apply_mv_eq (movePreservesIndex_of_isGradedTrivial ha hS ht) b hleg, ← hcls P hP s hs,
    hS.mv_mkPointClassOver_of_moves hL hK ha _ h₂]

/-- **EQ5.8.** If the class of `Θ.act P s` is the flow at the residues of `s` and the flow is
conjugated by the legal moves along characters, then for some `D₀` and every `D ≥ D₀` there is a
bounded coefficient family over `K(a)`, normalized at the top degree `D`, on whose small zero
locus `Θ` conjugates the moves of `FF t`. At the class of the inclusion of `K`, the residues of
`a` are legal; the characters there are normalized at the degree `D` and lifted to `K(a)`, and
the residues of a point of the small zero locus are a zero of the characters. -/
theorem conjugatesMovesOnZeroLocus_of_flow (p : ℕ) [Fact p.Prime] [CharP κ p] (hL : IsLarge k κ)
    (hK : K.FG) (ha : IsGaussTuple K a 1)
    (hS : IsAttachedSystem (fun t => (FF t).toGaussFamily ha) S)
    (hconj : Words.IsCharacterConjugate S p ΘY) (t : I) :
    ∃ D₀, ∀ D, D₀ ≤ D → ∃ c : Fin e → Fin e ⊕ Fin e → Fin (D + 1) → HahnSeries ℝ κ,
      IsLetterCharacterBound K a D c ∧ ConjugatesMovesOnZeroLocus p (FF t) Θ c := by
  have hP₀ : IsPt (K.val : K →ₐ[k] HahnSeries ℝ κ) := fun _ => rfl
  obtain ⟨D₀, ψ, A, B, hψ, hA, hB, hdeg, htop, hzl⟩ :=
    hconj t (mkPointClassOver ⟨K.val, hP₀⟩) _ (isLegal_residue_of_isGaussTuple hS ha)
  refine ⟨D₀, fun D hD => ?_⟩
  obtain ⟨cb, hcbL, hinr, hinl, hiff⟩ :=
    exists_normalized_characterSystem p
      (L := (S.defField (S.grade (mkPointClassOver ⟨K.val, hP₀⟩)) ⊔
        IntermediateField.adjoin k (range fun j => residue (a j))).toSubfield)
      hD ψ A B hψ hA hB hdeg htop
  obtain ⟨c, hc, hzero⟩ :=
    exists_integralLift (defField_sup_le_residueSubfield hS ha.absVal_le_one) p cb hcbL hinr hinl
  refine ⟨c, hc, fun z hz hsm Q₁ Q₂ h₁ h₂ => ?_⟩
  have hzr := hzl _ ((hiff fun j => residue (z j)).2 (hzero z hz hsm))
    (mkPointClassOver ⟨K.val, hP₀⟩) rfl
  have hz₁ : ∀ i, absVal ((z ∘ Sum.inl) i) ≤ 1 := fun i => hz _
  have hz₂ : ∀ i, absVal ((z ∘ Sum.inr) i) ≤ 1 := fun i => hz _
  refine (mkPointClassOver_eq_iff (P := ⟨_, Θ.isPt_act h₁.isPt hz₁⟩) (Q := ⟨Q₂, h₂.isPt⟩)).1 ?_
  rw [hcls _ h₁.isPt _ hz₁, ← hS.mv_mkPointClassOver_of_moves hL hK ha hP₀ h₁,
    ← hS.mv_mkPointClassOver_of_moves hL hK ha (Θ.isPt_act hP₀ hz₂) h₂, hcls _ hP₀ _ hz₂]
  exact hzr.symm

end Moves

end Singularity.Charts.Letter
