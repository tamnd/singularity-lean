/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.Equivariant.Points
import Singularity.Charts.Letter.System.Moves
import Singularity.Charts.Proof.Words.EvalShape
import Singularity.Charts.Proof.Words.GoodShape
import Singularity.Charts.Proof.Words.ShapeInstantiate

/-!
# Move chains along a shape

Part S3a of block B3.4b (the Henselian specialization of a letter) in the proof of Statement C
(issue #1435). Fix Gauss families `T i` over `K`, an index `i₀`, block constants `α₀` and a tuple
`dv` of `κ`. Each letter of a shape moves a point by a transformed embedding: the move letter
`((i, b), j)` by `T i` in the direction `b` at the constant series of block `j`, and the letter
`inr b` by `T i₀` in the direction `b` at the constant series of `dv`. A move chain along a shape
is a run of such moves in which every point after the first satisfies a predicate `OK`.

In a system attached to `T`, the backward move of `i₀` is the additive family at `-c j₀`, so a
legal shape is run letter by letter by a move chain ending in the class given by `evalShape`.

## Main definitions

* `Singularity.Charts.Letter.blockConstants`: the constant series of block `j` of `α₀`.
* `Singularity.Charts.Letter.IsLetterMove`: one letter of a shape as a move of points.
* `Singularity.Charts.Letter.IsMoveChain`: a chain of letter moves along a shape.

## Main results

* `Singularity.Charts.Letter.isMoveChain_append`: a chain along `l ++ l'` splits at a middle point.
* `Singularity.Charts.Letter.IsMoveChain.shapeInv`: the inverse shape runs a chain backwards.
* `Singularity.Charts.Letter.IsMoveChain.comp`: an isometric automorphism that fixes the constants
  carries chains to chains.
* `Singularity.Charts.Letter.IsMoveChain.induction`: a property kept by every letter move is kept
  along a chain.
* `Singularity.Words.MoveSystem.AdditiveFamily.mv_false_eq_rho_neg`: the backward move of `i₀` at
  a legal tuple `c` is the additive family at `-c j₀`.
* `Singularity.Charts.Letter.exists_isMoveChain_of_isLegalShape`: a legal shape is run by a move
  chain through points whose residues stay in a field containing the constants.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Set

universe u

namespace Singularity.Words.MoveSystem.AdditiveFamily

variable {F κ 𝒜 Y Ξ I : Type*} [Field F] [Field κ] [Algebra F κ] [Group 𝒜] [MulAction 𝒜 Y]
  [MulAction 𝒜 Ξ] {N n : ℕ} {i₀ : I}

/-- The backward move of `i₀` at a legal tuple `c` is the additive family at `-c j₀`: the forward
move undoes `rho (-c j₀)`, and the backward move undoes the forward one. -/
theorem mv_false_eq_rho_neg {S : MoveSystem F κ 𝒜 Y Ξ I N n} {j₀ : Fin N}
    (R : S.AdditiveFamily i₀ j₀) {y : Y} {c : Fin N → κ} (hc : S.IsLegal y c) :
    S.mv (i₀, false) c y = R.rho (-c j₀) y := by
  have hlegal : S.IsLegal (R.rho (-c j₀) y) c := by
    show AlgebraicIndependent (S.defField (S.grade (R.rho (-c j₀) y))) c
    rw [R.rho_grade]
    exact hc
  have hfwd : S.mv (i₀, true) c (R.rho (-c j₀) y) = y := by
    rw [R.rho_mv _ _ hlegal, ← R.rho_add, add_neg_cancel, R.rho_zero]
  calc S.mv (i₀, false) c y
      = S.mv (i₀, !true) c (S.mv (i₀, true) c (R.rho (-c j₀) y)) := by rw [hfwd]; rfl
    _ = R.rho (-c j₀) y := S.mv_inv i₀ true c _ hlegal

end Singularity.Words.MoveSystem.AdditiveFamily

namespace Singularity.Charts.Letter

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

variable {K : IntermediateField k (HahnSeries ℝ κ)} {I : Type*} {N n M : ℕ}
  {E : I → IntermediateField k (HahnSeries ℝ κ)} {T : ∀ i, GaussFamily (E i) K N} {i₀ : I}

/-- The constant series of block `j` of the block constants `α₀`. -/
noncomputable def blockConstants (α₀ : Fin (M * N) → κ) (j : Fin M) : Fin N → HahnSeries ℝ κ :=
  fun m => HahnSeries.C (α₀ (finProdFinEquiv (j, m)))

/-- One letter of a shape as a move of points: the move letter `((i, b), j)` is a transformed
embedding of `T i` in the direction `b` by the block constants of block `j`, and the letter
`inr b` is one of `T i₀` in the direction `b` by the constant series of `dv`. -/
def IsLetterMove (T : ∀ i, GaussFamily (E i) K N) (i₀ : I) (α₀ : Fin (M * N) → κ)
    (dv : Fin N → κ) :
    Words.ShapeLetter I (Fin M) → (K →ₐ[k] HahnSeries ℝ κ) → (K →ₐ[k] HahnSeries ℝ κ) → Prop
  | .inl ((i, b), j), Q, Q' => (T i).IsTransformedEmbedding b (blockConstants α₀ j) Q Q'
  | .inr b, Q, Q' => (T i₀).IsTransformedEmbedding b (fun m => HahnSeries.C (dv m)) Q Q'

/-- A chain of letter moves from `Q` to `Q'` along the shape `l`, each point after `Q` in `OK`. -/
def IsMoveChain (T : ∀ i, GaussFamily (E i) K N) (i₀ : I) (α₀ : Fin (M * N) → κ)
    (dv : Fin N → κ) (OK : (K →ₐ[k] HahnSeries ℝ κ) → Prop) :
    Words.Shape I M → (K →ₐ[k] HahnSeries ℝ κ) → (K →ₐ[k] HahnSeries ℝ κ) → Prop
  | [], Q, Q' => Q' = Q
  | x :: l, Q, Q' =>
    ∃ Q₁, OK Q₁ ∧ IsLetterMove T i₀ α₀ dv x Q Q₁ ∧ IsMoveChain T i₀ α₀ dv OK l Q₁ Q'

variable {α₀ : Fin (M * N) → κ} {dv : Fin N → κ}

/-- The inverse letter moves back: both cases are the reversed transformed embedding. -/
theorem IsLetterMove.inv {x : Words.ShapeLetter I (Fin M)} {Q Q' : K →ₐ[k] HahnSeries ℝ κ}
    (h : IsLetterMove T i₀ α₀ dv x Q Q') : IsLetterMove T i₀ α₀ dv x.inv Q' Q := by
  match x, h with
  | .inl ((i, _), _), h => exact GaussFamily.IsTransformedEmbedding.symm (T := T i) h
  | .inr _, h => exact GaussFamily.IsTransformedEmbedding.symm (T := T i₀) h

/-- A chain along `l ++ l'` is a chain along `l` followed by a chain along `l'`. -/
theorem isMoveChain_append {OK : (K →ₐ[k] HahnSeries ℝ κ) → Prop} (l l' : Words.Shape I M)
    (Q Q' : K →ₐ[k] HahnSeries ℝ κ) :
    IsMoveChain T i₀ α₀ dv OK (l ++ l') Q Q' ↔
      ∃ Q₁, IsMoveChain T i₀ α₀ dv OK l Q Q₁ ∧ IsMoveChain T i₀ α₀ dv OK l' Q₁ Q' := by
  induction l generalizing Q with
  | nil =>
    simp only [List.nil_append, IsMoveChain]
    exact ⟨fun h => ⟨Q, rfl, h⟩, by rintro ⟨_, rfl, h⟩; exact h⟩
  | cons x l ih =>
    simp only [List.cons_append, IsMoveChain]
    constructor
    · rintro ⟨Q₁, hok, hx, hrest⟩
      obtain ⟨Q₂, h₁, h₂⟩ := (ih Q₁).1 hrest
      exact ⟨Q₂, ⟨Q₁, hok, hx, h₁⟩, h₂⟩
    · rintro ⟨Q₂, ⟨Q₁, hok, hx, h₁⟩, h₂⟩
      exact ⟨Q₁, hok, hx, (ih Q₁).2 ⟨Q₂, h₁, h₂⟩⟩

/-- The inverse shape runs a chain from an `OK` point backwards. -/
theorem IsMoveChain.shapeInv {OK : (K →ₐ[k] HahnSeries ℝ κ) → Prop} {l : Words.Shape I M}
    {Q Q' : K →ₐ[k] HahnSeries ℝ κ} (hQ : OK Q) (h : IsMoveChain T i₀ α₀ dv OK l Q Q') :
    IsMoveChain T i₀ α₀ dv OK (Words.shapeInv l) Q' Q := by
  induction l generalizing Q with
  | nil => rw [IsMoveChain] at h; rw [h]; exact rfl
  | cons x l ih =>
    rw [IsMoveChain] at h
    obtain ⟨Q₁, hok, hx, hrest⟩ := h
    have hinv : Words.shapeInv (x :: l) = Words.shapeInv l ++ [x.inv] := by
      simp only [Words.shapeInv, List.map_cons, List.reverse_cons]
    rw [hinv, isMoveChain_append]
    refine ⟨Q₁, ih hok hrest, ?_⟩
    rw [IsMoveChain]
    exact ⟨Q, hQ, hx.inv, rfl⟩

/-- An isometric automorphism `γ` that fixes the constants and keeps `OK` carries a chain from a
point `Q` to a chain from `γ ∘ Q`. -/
theorem IsMoveChain.comp (γ : isometricAut k κ) {OK : (K →ₐ[k] HahnSeries ℝ κ) → Prop}
    (hOK : ∀ Q, OK Q → Q ∈ pointsOver K)
    (hγOK : ∀ Q, OK Q →
      OK (((γ : HahnSeries ℝ κ ≃ₐ[k] HahnSeries ℝ κ) : HahnSeries ℝ κ →ₐ[k] HahnSeries ℝ κ).comp Q))
    (hα : ∀ i, (γ : HahnSeries ℝ κ ≃ₐ[k] HahnSeries ℝ κ) (HahnSeries.C (α₀ i)) =
      HahnSeries.C (α₀ i))
    (hdv : ∀ m, (γ : HahnSeries ℝ κ ≃ₐ[k] HahnSeries ℝ κ) (HahnSeries.C (dv m)) =
      HahnSeries.C (dv m))
    {l : Words.Shape I M} {Q Q' : K →ₐ[k] HahnSeries ℝ κ} (hQ : Q ∈ pointsOver K)
    (h : IsMoveChain T i₀ α₀ dv OK l Q Q') :
    IsMoveChain T i₀ α₀ dv OK l
      (((γ : HahnSeries ℝ κ ≃ₐ[k] HahnSeries ℝ κ) : HahnSeries ℝ κ →ₐ[k] HahnSeries ℝ κ).comp Q)
      (((γ : HahnSeries ℝ κ ≃ₐ[k] HahnSeries ℝ κ) : HahnSeries ℝ κ →ₐ[k] HahnSeries ℝ κ).comp
        Q') := by
  induction l generalizing Q with
  | nil => rw [IsMoveChain] at h ⊢; rw [h]
  | cons x l ih =>
    rw [IsMoveChain] at h ⊢
    obtain ⟨Q₁, hok, hx, hrest⟩ := h
    refine ⟨_, hγOK Q₁ hok, ?_, ih (hOK Q₁ hok) hrest⟩
    match x, hx with
    | .inl ((i, b), j), hx =>
      have hmove := GaussFamily.IsTransformedEmbedding.smul (T := T i) γ (P := ⟨Q, hQ⟩)
        (Q := ⟨Q₁, hOK Q₁ hok⟩) hx
      have hfix : (fun m => (γ : HahnSeries ℝ κ ≃ₐ[k] HahnSeries ℝ κ) (blockConstants α₀ j m)) =
          blockConstants α₀ j := funext fun m => hα (finProdFinEquiv (j, m))
      rw [hfix] at hmove
      exact hmove
    | .inr b, hx =>
      have hmove := GaussFamily.IsTransformedEmbedding.smul (T := T i₀) γ (P := ⟨Q, hQ⟩)
        (Q := ⟨Q₁, hOK Q₁ hok⟩) hx
      rw [show (fun m => (γ : HahnSeries ℝ κ ≃ₐ[k] HahnSeries ℝ κ) (HahnSeries.C (dv m))) =
        fun m => HahnSeries.C (dv m) from funext hdv] at hmove
      exact hmove

/-- A property `G` of points that every letter move between `OK` points keeps is kept along a
chain that starts at an `OK` point. -/
theorem IsMoveChain.induction {OK G : (K →ₐ[k] HahnSeries ℝ κ) → Prop}
    (hG : ∀ x Q Q', OK Q → OK Q' → IsLetterMove T i₀ α₀ dv x Q Q' → G Q → G Q')
    {l : Words.Shape I M} {Q Q' : K →ₐ[k] HahnSeries ℝ κ} (h : IsMoveChain T i₀ α₀ dv OK l Q Q')
    (hQ : OK Q) (hGQ : G Q) : G Q' := by
  induction l generalizing Q with
  | nil => rw [IsMoveChain] at h; rw [h]; exact hGQ
  | cons x l ih =>
    rw [IsMoveChain] at h
    obtain ⟨Q₁, hok, hx, hrest⟩ := h
    exact ih hrest hok (hG x Q Q₁ hQ hok hx hGQ)

/-- **Move chains of a legal shape.** In a system attached to `T`, let the field `F` contain the
block constants `α₀`, and let `dv` be legal at every point with residues in `F`. A shape `l` that
is legal at the class of a point `Q` with residues in `F` is run by a move chain from `Q` through
points with residues in `F`, and the chain ends at a point of the class `evalShape`. -/
theorem exists_isMoveChain_of_isLegalShape
    {S : Words.MoveSystem k κ (isometricAut k κ) (PointClassOver K) (GradedEmbedding K) I N n}
    (hS : IsAttachedSystem T S) {j₀ : Fin N} (R : S.AdditiveFamily i₀ j₀)
    (F : IntermediateField k κ) (α₀ : Fin (M * N) → κ) (hα : ∀ i, α₀ i ∈ F) (dv : Fin N → κ)
    (hdv : ∀ P : pointsOver K, residueFieldImage P.1 ⊆ F → S.IsLegal (mkPointClassOver P) dv)
    (l : Words.Shape I M) (Q : K →ₐ[k] HahnSeries ℝ κ) (hQ : Q ∈ pointsOver K)
    (hl : Words.MoveSystem.IsLegalShape R l (fun j m => α₀ (finProdFinEquiv (j, m))) (dv j₀)
      (mkPointClassOver ⟨Q, hQ⟩))
    (hQF : residueFieldImage Q ⊆ F) :
    ∃ (Q' : K →ₐ[k] HahnSeries ℝ κ) (hQ' : Q' ∈ pointsOver K),
      mkPointClassOver ⟨Q', hQ'⟩ = Words.MoveSystem.evalShape R l
        (fun j m => α₀ (finProdFinEquiv (j, m))) (dv j₀) (mkPointClassOver ⟨Q, hQ⟩) ∧
      residueFieldImage Q' ⊆ F ∧
      IsMoveChain T i₀ α₀ dv (fun P => P ∈ pointsOver K ∧ residueFieldImage P ⊆ F) l Q Q' := by
  set α : Fin M → Fin N → κ := fun j m => α₀ (finProdFinEquiv (j, m))
  have hres : ∀ P : pointsOver K,
      residueFieldImage P.1 ⊆ F ↔ S.defField (S.grade (mkPointClassOver P)) ≤ F := fun P => by
    rw [← hS.2.1 P]
    exact SetLike.coe_subset_coe
  induction l generalizing Q with
  | nil => exact ⟨Q, hQ, rfl, hQF, rfl⟩
  | cons x l ih =>
    have hsplit := (Words.MoveSystem.isLegalShape_append (sh := [x]) (sh' := l)).1 hl
    -- The first letter moves `Q` to a point `P₁` of the class reached by `[x]`.
    obtain ⟨P₁, hx, hcls, hP₁F⟩ : ∃ P₁ : pointsOver K, IsLetterMove T i₀ α₀ dv x Q P₁.1 ∧
        Words.MoveSystem.evalShape R [x] α (dv j₀) (mkPointClassOver ⟨Q, hQ⟩) =
          mkPointClassOver P₁ ∧ residueFieldImage P₁.1 ⊆ F := by
      match x, hsplit.1 with
      | .inl ((i, b), j), hleg =>
        obtain ⟨hleg, -⟩ := hleg
        have hc : S.IsLegal (mkPointClassOver ⟨Q, hQ⟩) (α j) := hleg
        obtain ⟨P₁, hte, hmv⟩ := hS.exists_isTransformedEmbedding_C i b ⟨Q, hQ⟩ hc
        refine ⟨P₁, hte, hmv, (hres P₁).2 ?_⟩
        rw [← hmv]
        refine (S.defField_mv _ _ _ hc).trans (sup_le ((hres _).1 hQF) ?_)
        exact IntermediateField.adjoin_le_iff.2 (range_subset_iff.2 fun m => hα _)
      | .inr b, _ =>
        have hc := hdv ⟨Q, hQ⟩ hQF
        obtain ⟨P₁, hte, hmv⟩ := hS.exists_isTransformedEmbedding_C i₀ b ⟨Q, hQ⟩ hc
        have hrho : R.rho (if b then dv j₀ else -dv j₀) (mkPointClassOver ⟨Q, hQ⟩) =
            mkPointClassOver P₁ := by
          rw [← hmv]
          cases b
          · exact (R.mv_false_eq_rho_neg hc).symm
          · exact (R.rho_mv _ _ hc).symm
        refine ⟨P₁, hte, hrho, (hres P₁).2 ?_⟩
        rw [← hrho, R.rho_grade]
        exact (hres _).1 hQF
    have hl₁ := hsplit.2
    rw [hcls] at hl₁
    obtain ⟨Q', hQ', hev, hQ'F, hchain⟩ := ih P₁.1 P₁.2 hP₁F hl₁
    refine ⟨Q', hQ', ?_, hQ'F, ?_⟩
    · rw [show x :: l = [x] ++ l from rfl, Words.MoveSystem.evalShape_append, hcls]
      exact hev
    · rw [IsMoveChain]
      exact ⟨P₁.1, ⟨P₁.2, hP₁F⟩, hx, hchain⟩

end Singularity.Charts.Letter
