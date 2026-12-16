/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Ascent
import Singularity.Charts.ModelLarge
import Singularity.Charts.Translation
import Singularity.Charts.Proof.MovePoint

/-!
# Moves of points by letters

Item Θ2b-6a of issue #1435. A letter `g` over `(L, a)` moves a point `P` of `L` by a tuple `a'`
to the point `P'` (Definition 20.2.7, `Charts.Moves`) when some isometric automorphism `j` of
`Ω` agrees with `P` on `L`, sends `a` to `a'`, and `P' = j ∘ g` on `L`. This file records the
basic facts about this relation: the moved point is unique when `g` maps `L` into the
henselization of `L(a)`, it exists for a Gauss tuple `a` in a large model, and moves invert,
compose with isometries and carry Gauss tuples.

## Main results

* `Charts.LetterMovesBy`: `g` moves `P` by `a'` to `P'`.
* `Charts.map_aeval_eq_eval₂`: an automorphism that is `P` on `L` and sends `a` to `a'` maps
  `R(a)` to `R^P(a')`.
* `Charts.eqOn_henselization_adjoinTuple`: isometric automorphisms that agree on `L` and on `a`
  agree on the henselization of `L(a)`.
* `Charts.LetterMovesBy.unique`: a letter moves a point to at most one point.
* `Charts.exists_letterMovesBy`: existence, for a large model (Proposition 20.2.4(c)).
* `Charts.LetterMovesBy.inv`, `Charts.LetterMovesBy.isometric_comp`,
  `Charts.LetterMovesBy.gauss`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

noncomputable section

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

variable (L : IntermediateField k (HahnSeries ℝ κ)) {N : ℕ} (a : Fin N → HahnSeries ℝ κ)

/-- `g` moves the point `P` by the tuple `a'` to the point `P'` (Definition 20.2.7, with the
point functions): `Charts.Moves` for `pointFun L P` and `pointFun L P'`. -/
def LetterMovesBy (g : Ω ≃+* Ω) (a' : Fin N → Ω) (P P' : L →+* Ω) : Prop :=
  Moves L a g (pointFun L P) a' (pointFun L P')

/-- A letter over `(L, a)`: an isometric automorphism of `Ω` that maps `L` into the
henselization of `L(a)`. -/
def IsLetter (g : Ω ≃+* Ω) : Prop :=
  IsIsometric g ∧ ∀ f : L, g f ∈ henselization (adjoinTuple L a)

variable {L a}

/-- `Charts.LetterMoves` is `Charts.LetterMovesBy` with `a' = a`. -/
theorem letterMoves_iff_letterMovesBy {g : Ω ≃+* Ω} {P P' : L →+* Ω} :
    LetterMoves L a g P P' ↔ LetterMovesBy L a g a P P' :=
  Iff.rfl

/-- The point function of `P` at an element of `L`. -/
theorem pointFun_of_mem (P : L →+* Ω) {x : Ω} (hx : x ∈ L) : pointFun L P x = P ⟨x, hx⟩ := by
  change P (ofAmbient L x) = _
  rw [ofAmbient_of_mem hx]

@[simp]
theorem pointFun_coe (P : L →+* Ω) (f : L) : pointFun L P f = P f :=
  pointFun_of_mem P f.2

/-- Two ring automorphisms of `Ω` that agree on `L` and on `a` agree on `L(a)`. -/
theorem ringEquiv_eqOn_adjoinTuple {j j' : Ω ≃+* Ω} (hL : ∀ f : L, j f = j' f)
    (ha : ∀ i, j (a i) = j' (a i)) : ∀ x ∈ adjoinTuple L a, j x = j' x := by
  intro x hx
  have hle : (adjoinTuple L a).toSubfield ≤
      (j : Ω →+* Ω).eqLocusField (j' : Ω →+* Ω) := by
    rw [adjoinTuple, IntermediateField.adjoin_toSubfield]
    refine Subfield.closure_le.2 ?_
    rintro y (⟨c, rfl⟩ | hy | ⟨i, rfl⟩)
    · exact hL ⟨_, L.algebraMap_mem c⟩
    · exact hL ⟨y, hy⟩
    · exact ha i
  exact hle hx

/-- An element of `L(a)` is a quotient `R(a) / S(a)` of polynomials over `L`. -/
theorem exists_aeval_div_of_mem_adjoinTuple {x : Ω} (hx : x ∈ adjoinTuple L a) :
    ∃ R S : MvPolynomial (Fin N) L,
      x = MvPolynomial.aeval a R / MvPolynomial.aeval a S := by
  have hle : Algebra.adjoin k ((L : Set Ω) ∪ Set.range a) ≤
      ((MvPolynomial.aeval a : MvPolynomial (Fin N) L →ₐ[L] Ω).range).restrictScalars k := by
    refine Algebra.adjoin_le ?_
    rintro y (hy | ⟨i, rfl⟩)
    · exact ⟨MvPolynomial.C ⟨y, hy⟩, by simp⟩
    · exact ⟨MvPolynomial.X i, by simp⟩
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hx
  obtain ⟨R, rfl⟩ := hle hr
  obtain ⟨S, rfl⟩ := hle hs
  exact ⟨R, S, rfl⟩

/-- A ring automorphism `j` of `Ω` that is `P` on `L` and sends `a` to `a'` maps `R(a)` to
`R^P(a')`. -/
theorem map_aeval_eq_eval₂ {j : Ω ≃+* Ω} {P : L →+* Ω} {a' : Fin N → Ω}
    (hjL : ∀ f : L, j f = P f) (hja : ∀ i, j (a i) = a' i) (R : MvPolynomial (Fin N) L) :
    j (MvPolynomial.aeval a R) = MvPolynomial.eval₂ P a' R := by
  have h1 : P = j.toRingHom.comp (algebraMap L Ω) := RingHom.ext fun f => (hjL f).symm
  have h2 : a' = fun i => j.toRingHom (a i) := funext fun i => (hja i).symm
  rw [h1, h2, MvPolynomial.aeval_def]
  exact MvPolynomial.hom_eval₂ R (algebraMap L Ω) j.toRingHom a

/-- Two isometric automorphisms of `Ω` that agree on `L` and on `a` agree on the henselization
of `L(a)`: they agree on `L(a)`, and the henselization lies in the closure of `L(a)`, where
`|j x - j' x| ≤ |x - c|` for every `c ∈ L(a)`. -/
theorem eqOn_henselization_adjoinTuple {j j' : Ω ≃+* Ω} (hj : IsIsometric j)
    (hj' : IsIsometric j') (hL : ∀ f : L, j f = j' f) (ha : ∀ i, j (a i) = j' (a i)) :
    ∀ x ∈ henselization (adjoinTuple L a), j x = j' x := by
  intro x hx
  by_contra hne
  have hpos : 0 < absVal (j x - j' x) := (absVal (κ := κ)).pos_iff.2 (sub_ne_zero.2 hne)
  obtain ⟨c, hc, hlt⟩ := hx.2 _ hpos
  have e : j x - j' x = j (x - c) - j' (x - c) := by
    rw [map_sub, map_sub, ringEquiv_eqOn_adjoinTuple hL ha c hc]
    ring
  have hle : absVal (j x - j' x) ≤ absVal (x - c) := by
    rw [e]
    refine (Valuation.map_sub _ _ _).trans ?_
    rw [hj, hj', max_self]
  exact lt_irrefl _ (hle.trans_lt hlt)

/-- A letter moves a point by a tuple to at most one point. -/
theorem LetterMovesBy.unique {g : Ω ≃+* Ω} (hg : IsLetter L a g) {a' : Fin N → Ω}
    {P P₁ P₂ : L →+* Ω} (h₁ : LetterMovesBy L a g a' P P₁) (h₂ : LetterMovesBy L a g a' P P₂) :
    P₁ = P₂ := by
  obtain ⟨j₁, hj₁, hL₁, ha₁, hP₁⟩ := h₁
  obtain ⟨j₂, hj₂, hL₂, ha₂, hP₂⟩ := h₂
  refine RingHom.ext fun f => ?_
  have e := eqOn_henselization_adjoinTuple hj₁ hj₂ (L := L) (a := a)
    (fun f => (hL₁ f f.2).trans (hL₂ f f.2).symm) (fun i => (ha₁ i).trans (ha₂ i).symm) _ (hg.2 f)
  calc P₁ f = pointFun L P₁ f := (pointFun_coe P₁ f).symm
    _ = j₁ (g f) := hP₁ f f.2
    _ = j₂ (g f) := e
    _ = pointFun L P₂ f := (hP₂ f f.2).symm
    _ = P₂ f := pointFun_coe P₂ f

/-- An isometric `g` moves points to points. -/
theorem LetterMovesBy.isIsometricEmbedding {g : Ω ≃+* Ω} (hg : IsIsometric g) {a' : Fin N → Ω}
    {P P' : L →+* Ω} (h : LetterMovesBy L a g a' P P') : IsIsometricEmbedding P' := by
  obtain ⟨j, hj, -, -, hP⟩ := h
  intro f
  rw [← pointFun_coe P' f, hP f f.2, hj, hg]

/-- **Existence** (Proposition 20.2.4(c) for a large model). If `a` is a Gauss tuple of radius
`1` over `L` and `a'` is a Gauss tuple of radius `1` over the point `P`, then an isometric `g`
moves `P` by `a'` to some point. -/
theorem exists_letterMovesBy (hκ : IsLarge k κ) (hL : Algebra.trdeg k L ≤ Cardinal.aleph0)
    {g : Ω ≃+* Ω} (hg : IsIsometric g) (ha : IsGaussTuple L a fun _ => 1) (P : IsoPoint L)
    {a' : Fin N → Ω}
    (ha' : ∀ Q : MvPolynomial (Fin N) L, absVal (MvPolynomial.eval₂ P.1 a' Q) = gaussNorm Q 1) :
    ∃ P' : IsoPoint L, LetterMovesBy L a g a' P.1 P'.1 := by
  obtain ⟨j, hj, hjL, hja⟩ := hκ.exists_isIsometric_of_isGaussTuple hL ha (fun _ => one_pos) ha'
  refine ⟨⟨(j.toRingHom.comp g.toRingHom).comp L.val.toRingHom, fun f => ?_⟩, j, hj,
    fun f hf => ?_, hja, fun f hf => ?_⟩
  · change absVal (j (g f)) = _
    rw [hj, hg]
  · rw [pointFun_of_mem _ hf]
    exact hjL ⟨f, hf⟩
  · rw [pointFun_of_mem _ hf]
    rfl

/-- **Inverse.** If `g` moves `P` by `a'` to `P'`, then `g⁻¹` moves `P'` by `a'` to `P` over
`(L, g⁻¹ a)`, with witness `j ∘ g`. -/
theorem LetterMovesBy.inv {g : Ω ≃+* Ω} (hg : IsIsometric g) {a' : Fin N → Ω} {P P' : L →+* Ω}
    (h : LetterMovesBy L a g a' P P') :
    LetterMovesBy L (fun i => g.symm (a i)) g.symm a' P' P := by
  obtain ⟨j, hj, hjL, hja, hP⟩ := h
  refine ⟨g.trans j, fun f => by rw [RingEquiv.trans_apply, hj, hg], fun f hf => ?_,
    fun i => ?_, fun f hf => ?_⟩
  · rw [RingEquiv.trans_apply, hP f hf]
  · rw [RingEquiv.trans_apply, RingEquiv.apply_symm_apply, hja]
  · rw [RingEquiv.trans_apply, RingEquiv.apply_symm_apply, hjL f hf]

/-- **Inverse**, for a letter that fixes `a`. -/
theorem LetterMovesBy.inv_of_fix {g : Ω ≃+* Ω} (hg : IsIsometric g) (hga : ∀ i, g (a i) = a i)
    {a' : Fin N → Ω} {P P' : L →+* Ω} (h : LetterMovesBy L a g a' P P') :
    LetterMovesBy L a g.symm a' P' P := by
  have e : (fun i => g.symm (a i)) = a := funext fun i => g.symm_apply_eq.2 (hga i).symm
  have h' := h.inv hg
  rwa [e] at h'

/-- **Equivariance.** Composing both points with an isometric `h` and moving the tuple by `h`
keeps the move, with witness `h ∘ j`. -/
theorem LetterMovesBy.isometric_comp {g h : Ω ≃+* Ω} (hh : IsIsometric h) {a' : Fin N → Ω}
    {P P' : L →+* Ω} (hm : LetterMovesBy L a g a' P P') :
    LetterMovesBy L a g (fun i => h (a' i)) (h.toRingHom.comp P) (h.toRingHom.comp P') := by
  obtain ⟨j, hj, hjL, hja, hP⟩ := hm
  refine ⟨j.trans h, fun f => by rw [RingEquiv.trans_apply, hh, hj], fun f hf => ?_,
    fun i => by rw [RingEquiv.trans_apply, hja], fun f hf => ?_⟩
  · rw [RingEquiv.trans_apply, hjL f hf, pointFun_of_mem _ hf, pointFun_of_mem _ hf]
    rfl
  · rw [RingEquiv.trans_apply, ← hP f hf, pointFun_of_mem _ hf, pointFun_of_mem _ hf]
    rfl

/-- **Gauss tuples.** If the isometric `g` fixes `a` and `a` is a Gauss tuple of radius `1` over
`L`, then a move by `a'` to `P'` makes `a'` a Gauss tuple of radius `1` over `P'`:
`Q^{P'}(a') = j (g (Q(a)))`. -/
theorem LetterMovesBy.gauss {g : Ω ≃+* Ω} (hg : IsIsometric g) (hga : ∀ i, g (a i) = a i)
    (ha : IsGaussTuple L a fun _ => 1) {a' : Fin N → Ω} {P P' : L →+* Ω}
    (h : LetterMovesBy L a g a' P P') :
    ∀ Q : MvPolynomial (Fin N) L, absVal (MvPolynomial.eval₂ P' a' Q) = gaussNorm Q 1 := by
  obtain ⟨j, hj, -, hja, hP⟩ := h
  intro Q
  rw [← map_aeval_eq_eval₂ (j := g.trans j)
    (fun f => by rw [RingEquiv.trans_apply, ← hP f f.2, pointFun_coe])
    (fun i => by rw [RingEquiv.trans_apply, hga, hja]), RingEquiv.trans_apply, hj, hg]
  exact ha Q

end

end Singularity.Charts
