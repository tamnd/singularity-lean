/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.SetTheory.Cardinal.Subfield
import Singularity.Flows.Proof.Large.Graded
import Singularity.Flows.Proof.Large.Hahn

/-!
# Isometries, graded-trivial automorphisms and the near-identity extension

The move system of the `Θ` build acts on points `L →+* Ω` of a subfield `L` of `Ω = κ((t^ℝ))`
through ring automorphisms of `Ω`, which need not fix the ground field `k`. This file sets up the
two groups involved and the extension theorem in that ring form.

* `isometryGroup`: the automorphisms `g` of `Ω` with `|g f| = |f|`.
* `gradedTrivial`: the automorphisms trivial on the graded ring, `|g f - f| < |f|` for `f ≠ 0`.
  They are isometric, and normal among the isometries.

The extension theorems `LargeField.exists_algEquiv_of_isTrivialOnGraded` and
`LargeField.exists_algEquiv_comp_eq` are stated for `k`-embeddings into a large valued field over
`k`. Every ring hom into `Ω` is linear over the prime subfield `⊥` of `κ`, since two ring homs out
of `⊥` agree, and `Ω` is a large valued field over `⊥`: a field `κ` of uncountable transcendence
degree over `k` is uncountable, while `⊥` is countable, so `κ` has uncountable transcendence
degree over `⊥` as well. This gives the ring forms.

## Main results

* `Charts.gradedTrivial_le_isometryGroup`, `Charts.normal_gradedTrivial_subgroupOf`.
* `Charts.aleph0_lt_trdeg_bot`: `κ` has uncountable transcendence degree over its prime subfield.
* `Charts.exists_gradedTrivial_extend`: a ring hom `σ` of a subfield `M ⊆ Ω` with
  `|σ a - a| < |a|` for `a ≠ 0` is the restriction of a graded-trivial automorphism.
* `Charts.exists_gradedTrivial_comp_eq`: two ring homs `η, φ` of a field into `Ω` with
  `|φ x - η x| < |η x|` for `x ≠ 0` differ by a graded-trivial automorphism, `φ = g ∘ η`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Cardinal

universe u

namespace Singularity.Charts

variable {κ : Type u} [Field κ]

local notation "Ω" => HahnSeries ℝ κ

/-- The isometric ring automorphisms of `Ω`. -/
def isometryGroup : Subgroup (Ω ≃+* Ω) where
  carrier := {g | IsIsometric g}
  one_mem' _ := rfl
  mul_mem' {g h} hg hh f := (hg (h f)).trans (hh f)
  inv_mem' {g} hg f := by
    have := hg (g.symm f)
    exact this.symm.trans (congrArg absVal (g.apply_symm_apply f))

theorem mem_isometryGroup {g : Ω ≃+* Ω} : g ∈ isometryGroup ↔ IsIsometric g := Iff.rfl

/-- The ring automorphisms of `Ω` trivial on the graded ring: `|g f - f| < |f|` for `f ≠ 0`. -/
def gradedTrivial : Subgroup (Ω ≃+* Ω) where
  carrier := {g | ∀ f : Ω, f ≠ 0 → absVal (g f - f) < absVal f}
  one_mem' f hf := by
    change absVal (f - f) < absVal f
    simpa using (absVal (κ := κ)).pos_iff.2 hf
  mul_mem' {g h} hg hh f hf := by
    have hhf : absVal (h f) = absVal f := Valuation.map_eq_of_sub_lt _ (hh f hf)
    have h0 : h f ≠ 0 := (map_ne_zero h).2 hf
    have key : (g * h) f - f = (g (h f) - h f) + (h f - f) := by
      change g (h f) - f = _
      ring
    rw [key]
    exact Valuation.map_add_lt _ ((hg (h f) h0).trans_eq hhf) (hh f hf)
  inv_mem' {g} hg f hf := by
    have h0 : g.symm f ≠ 0 := (map_ne_zero g.symm).2 hf
    have h1 := hg (g.symm f) h0
    rw [g.apply_symm_apply] at h1
    have h2 : absVal (g.symm f) = absVal f := (Valuation.map_eq_of_sub_lt _ h1).symm
    change absVal (g.symm f - f) < absVal f
    rw [Valuation.map_sub_swap, ← h2]
    exact h1

theorem mem_gradedTrivial {g : Ω ≃+* Ω} :
    g ∈ gradedTrivial ↔ ∀ f : Ω, f ≠ 0 → absVal (g f - f) < absVal f := Iff.rfl

/-- Graded-trivial automorphisms are isometric. -/
theorem gradedTrivial_le_isometryGroup : (gradedTrivial (κ := κ)) ≤ isometryGroup := by
  intro g hg f
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · exact Valuation.map_eq_of_sub_lt _ (hg f hf)

/-- An isometric conjugate of a graded-trivial automorphism is graded trivial. -/
theorem conj_mem_gradedTrivial {g h : Ω ≃+* Ω} (hg : g ∈ gradedTrivial) (hh : IsIsometric h) :
    h * g * h⁻¹ ∈ gradedTrivial (κ := κ) := by
  intro f hf
  have h0 : h.symm f ≠ 0 := (map_ne_zero h.symm).2 hf
  have hs : absVal (h.symm f) = absVal f := by
    have := hh (h.symm f)
    rwa [h.apply_symm_apply, eq_comm] at this
  change absVal (h (g (h.symm f)) - f) < absVal f
  have e : h (g (h.symm f)) - f = h (g (h.symm f) - h.symm f) := by
    rw [map_sub, h.apply_symm_apply]
  rw [e, hh, ← hs]
  exact hg _ h0

/-- The graded-trivial automorphisms form a normal subgroup of the isometries. -/
theorem normal_gradedTrivial_subgroupOf :
    ((gradedTrivial (κ := κ)).subgroupOf isometryGroup).Normal where
  conj_mem n hn g := by
    rw [Subgroup.mem_subgroupOf] at hn ⊢
    exact conj_mem_gradedTrivial hn g.2

/-- Two ring homs out of the prime subfield agree. -/
theorem ringHom_bot_ext {R : Type*} [DivisionRing R] (f g : (⊥ : Subfield κ) →+* R) :
    f = g := by
  ext x
  have hx : (x : κ) ∈ (⊥ : Subfield (⊥ : Subfield κ)).map (⊥ : Subfield κ).subtype := by
    rw [Subfield.map_bot]
    exact x.2
  obtain ⟨y, hy, hyx⟩ := Subfield.mem_map.1 hx
  obtain rfl : y = x := Subtype.ext hyx
  exact (bot_le : ⊥ ≤ RingHom.eqLocusField f g) hy

/-- A field of uncountable transcendence degree over `k` has uncountable transcendence degree
over its prime subfield: it is uncountable, and the prime subfield is countable. -/
theorem aleph0_lt_trdeg_bot {k : Type*} [Field k] [Algebra k κ] [IsAlgClosed κ]
    (h0 : ℵ₀ < Algebra.trdeg k κ) : ℵ₀ < Algebra.trdeg (⊥ : Subfield κ) κ := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis (⊥ : Subfield κ) κ
  rw [← hs.cardinalMk_eq_trdeg]
  by_contra! h
  have hB : #(⊥ : Subfield κ) ≤ ℵ₀ := by
    have := Subfield.cardinalMk_closure_le_max (∅ : Set κ)
    simpa [Subfield.closure_empty] using this
  have hκ : #κ ≤ ℵ₀ :=
    (IsAlgClosed.cardinal_le_max_transcendence_basis' _ hs).trans
      (max_le (max_le hB h) le_rfl)
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis k κ
  have ht' : Algebra.trdeg k κ ≤ #κ := by
    rw [← ht.cardinalMk_eq_trdeg]
    exact mk_set_le t
  exact not_le.2 h0 (ht'.trans hκ)

/-- `Ω` is a large valued field over the prime subfield of `κ`. -/
theorem isLargeValuedField_bot {k : Type*} [Field k] [Algebra k κ] [IsAlgClosed κ]
    (h0 : ℵ₀ < Algebra.trdeg k κ) :
    IsLargeValuedField (⊥ : Subfield κ) (absVal (κ := κ)) :=
  isLargeValuedField_absVal (aleph0_lt_trdeg_bot h0)

/-- **The near-identity extension, ring form.** A ring hom `σ` of a subfield `M` of `Ω` with
`|σ a - a| < |a|` for `a ≠ 0` is the restriction of a graded-trivial automorphism of `Ω`. -/
theorem exists_gradedTrivial_extend {k : Type*} [Field k] [Algebra k κ] {p : ℕ} [Fact p.Prime]
    [CharP κ p] [IsAlgClosed κ] (h0 : ℵ₀ < Algebra.trdeg k κ) (M : Subfield Ω) (σ : M →+* Ω)
    (hσ : ∀ a : M, (a : Ω) ≠ 0 → absVal (σ a - (a : Ω)) < absVal (a : Ω)) :
    ∃ g ∈ gradedTrivial (κ := κ), ∀ a : M, g a = σ a := by
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap κ Ω).injective p
  let B := (⊥ : Subfield κ)
  have hmem : ∀ x : B, algebraMap B Ω x ∈ M := fun x => by
    rw [show algebraMap B Ω x = algebraMap κ Ω x by
      rw [HahnSeries.algebraMap_apply, HahnSeries.algebraMap_apply]; rfl]
    have hx : algebraMap κ Ω x ∈ (⊥ : Subfield κ).map (algebraMap κ Ω) :=
      Subfield.mem_map.2 ⟨x, x.2, rfl⟩
    rw [Subfield.map_bot] at hx
    exact (bot_le : ⊥ ≤ M) hx
  let L : IntermediateField B Ω := M.toIntermediateField hmem
  let σL : L →+* Ω := σ
  let σ' : L →ₐ[B] Ω :=
    { σL with
      commutes' := fun r =>
        DFunLike.congr_fun (ringHom_bot_ext (σL.comp (algebraMap B L)) (algebraMap B Ω)) r }
  obtain ⟨g, hg, hgσ⟩ := LargeField.exists_algEquiv_of_isTrivialOnGraded
    (isLargeValuedField_bot h0) σ' fun a ha => hσ a ha
  exact ⟨g.toRingEquiv, hg, fun a => hgσ a⟩

/-- **Graded-trivial transitivity, ring form.** Two ring homs `η, φ` of a field into `Ω` with
`|φ x - η x| < |η x|` for `x ≠ 0` differ by a graded-trivial automorphism: `φ = g ∘ η`. -/
theorem exists_gradedTrivial_comp_eq {k : Type*} [Field k] [Algebra k κ] {p : ℕ} [Fact p.Prime]
    [CharP κ p] [IsAlgClosed κ] (h0 : ℵ₀ < Algebra.trdeg k κ) {M : Type*} [Field M]
    (η φ : M →+* Ω) (hφ : ∀ x : M, x ≠ 0 → absVal (φ x - η x) < absVal (η x)) :
    ∃ g ∈ gradedTrivial (κ := κ), ∀ x : M, g (η x) = φ x := by
  let e := η.rangeRestrictFieldEquiv
  obtain ⟨g, hg, hge⟩ := exists_gradedTrivial_extend h0 η.fieldRange
    (φ.comp e.symm.toRingHom) fun a ha => by
      obtain ⟨x, rfl⟩ := e.surjective a
      have hx : x ≠ 0 := by
        rintro rfl
        exact ha (by simp)
      simpa [e] using hφ x hx
  refine ⟨g, hg, fun x => ?_⟩
  simpa [e] using hge (e x)

end Singularity.Charts
