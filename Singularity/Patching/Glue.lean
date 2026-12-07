/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Patching.Elementary

/-!
# Gluing with interiors

This file proves Lemma 10.3.5 of Volume 10 of the handbook: the gluing hypothesis P1, which is stated for plain sets, gives gluing for the interior relations.

## Main results

* `PatchingSystem.GluingProperty`: the gluing hypothesis P1 on its own, and `PatchingSystem.Hypotheses.gluingProperty`.
* `PatchingSystem.glue_interior_of`: (a) from P1 alone.
* `PatchingSystem.glue_interior`: (a), two models that see a PL function `ψ` on a neighbourhood of `K ∩ {ψ ≤ c}`, resp. of `K ∩ {ψ ≥ b}`, and match on a neighbourhood of the band, glue to one model.
* `PatchingSystem.glue_collar`: (b), gluing along a level of a universally seen PL function over a compact set.
-/

universe u v

open Set

namespace Singularity

namespace Patching

namespace PatchingSystem

variable {G : PatchingSystem.{u, v}} {S : Finset Var} {D : ℕ}

open PLFun

variable (G) in
/-- The gluing hypothesis P1 on its own: two models that match on a band of a PL function glue to one model. It is the field `gluing` of `Hypotheses`. -/
def GluingProperty : Prop :=
  ∀ {S : Finset Var} (C : Set (G.L S)) (ψ : G.PLFun S) (x y : ℝ) (s t : G.M S), x < y →
    C ∩ {z | ψ.eval z ≤ y} ⊆ G.VisPL s ψ → C ∩ {z | x ≤ ψ.eval z} ⊆ G.VisPL t ψ →
    C ∩ {z | x ≤ ψ.eval z ∧ ψ.eval z ≤ y} ⊆ G.Mt s t →
    ∃ r : G.M S, C ∩ {z | ψ.eval z ≤ y} ⊆ G.Mt r s ∧ C ∩ {z | x ≤ ψ.eval z} ⊆ G.Mt r t

/-- P1 as a field of `Hypotheses`. -/
theorem Hypotheses.gluingProperty (hG : G.Hypotheses D) : G.GluingProperty := by
  intro S C ψ x y s t hxy hs ht hst
  exact hG.gluing C ψ x y s t hxy hs ht hst

/-- Lemma 10.3.5(a), gluing with interiors, from P1 alone. -/
theorem glue_interior_of (hglue : G.GluingProperty) {K : Set (G.L S)} (ψ : G.PLFun S) {b c : ℝ}
    (hbc : b < c) {s t : G.M S}
    (hs : K ∩ {z | ψ.eval z ≤ c} ⊆ interior (G.VisPL s ψ))
    (ht : K ∩ {z | b ≤ ψ.eval z} ⊆ interior (G.VisPL t ψ))
    (hst : K ∩ {z | b ≤ ψ.eval z ∧ ψ.eval z ≤ c} ⊆ interior (G.Mt s t)) :
    ∃ r : G.M S, K ∩ {z | ψ.eval z ≤ c} ⊆ interior (G.Mt r s) ∧
      K ∩ {z | b ≤ ψ.eval z} ⊆ interior (G.Mt r t) := by
  set x := b + (c - b) / 3 with hx
  set y := c - (c - b) / 3 with hy
  have hbx : b < x := by rw [hx]; linarith
  have hxy : x < y := by rw [hx, hy]; linarith
  have hyc : y < c := by rw [hy]; linarith
  have hcont := ψ.continuous_eval
  set C' : Set (G.L S) := {z | (y < ψ.eval z ∨ z ∈ interior (G.VisPL s ψ)) ∧
    (ψ.eval z < x ∨ z ∈ interior (G.VisPL t ψ)) ∧
    ((ψ.eval z < x ∨ y < ψ.eval z) ∨ z ∈ interior (G.Mt s t))} with hC'
  have hC'open : IsOpen C' := by
    refine ((isOpen_lt continuous_const hcont).union isOpen_interior).inter
      (((isOpen_lt hcont continuous_const).union isOpen_interior).inter
        (((isOpen_lt hcont continuous_const).union (isOpen_lt continuous_const hcont)).union
          isOpen_interior))
  have hKC' : K ⊆ C' := by
    intro z hz
    refine ⟨?_, ?_, ?_⟩
    · by_cases h : y < ψ.eval z
      · exact Or.inl h
      · exact Or.inr (hs ⟨hz, by show ψ.eval z ≤ c; linarith [not_lt.mp h]⟩)
    · by_cases h : ψ.eval z < x
      · exact Or.inl h
      · exact Or.inr (ht ⟨hz, by show b ≤ ψ.eval z; linarith [not_lt.mp h]⟩)
    · by_cases h : ψ.eval z < x ∨ y < ψ.eval z
      · exact Or.inl h
      · rw [not_or, not_lt, not_lt] at h
        exact Or.inr (hst ⟨hz, by linarith [h.1], by linarith [h.2]⟩)
  obtain ⟨r, hrs, hrt⟩ := hglue C' ψ x y s t hxy
    (fun z hz => by
      rcases hz.1.1 with h | h
      · exact absurd hz.2 (not_le.mpr h)
      · exact interior_subset h)
    (fun z hz => by
      rcases hz.1.2.1 with h | h
      · exact absurd hz.2 (not_le.mpr h)
      · exact interior_subset h)
    (fun z hz => by
      rcases hz.1.2.2 with h | h
      · rcases h with h | h
        · exact absurd hz.2.1 (not_le.mpr h)
        · exact absurd hz.2.2 (not_le.mpr h)
      · exact interior_subset h)
  have hO1 : C' ∩ {z | ψ.eval z < y} ⊆ interior (G.Mt r s) :=
    interior_maximal (fun z hz => hrs ⟨hz.1, show ψ.eval z ≤ y from le_of_lt hz.2⟩)
      (hC'open.inter (isOpen_lt hcont continuous_const))
  have hO2 : C' ∩ {z | x < ψ.eval z} ⊆ interior (G.Mt r t) :=
    interior_maximal (fun z hz => hrt ⟨hz.1, show x ≤ ψ.eval z from le_of_lt hz.2⟩)
      (hC'open.inter (isOpen_lt continuous_const hcont))
  refine ⟨r, fun z hz => ?_, fun z hz => ?_⟩
  · by_cases h : ψ.eval z < y
    · exact hO1 ⟨hKC' hz.1, h⟩
    · have h1 : z ∈ interior (G.Mt r t) := hO2 ⟨hKC' hz.1, show x < ψ.eval z by linarith [not_lt.mp h]⟩
      have h2 : z ∈ interior (G.Mt s t) :=
        hst ⟨hz.1, by linarith [not_lt.mp h], hz.2⟩
      exact mem_interior_mt_trans h1 (mem_interior_mt_symm h2)
  · by_cases h : x < ψ.eval z
    · exact hO2 ⟨hKC' hz.1, h⟩
    · have h1 : z ∈ interior (G.Mt r s) := hO1 ⟨hKC' hz.1, show ψ.eval z < y by linarith [not_lt.mp h]⟩
      have h2 : z ∈ interior (G.Mt s t) :=
        hst ⟨hz.1, hz.2, by linarith [not_lt.mp h]⟩
      exact mem_interior_mt_trans h1 h2

/-- Lemma 10.3.5(a), gluing with interiors. -/
theorem glue_interior (hG : G.Hypotheses D) {K : Set (G.L S)} (ψ : G.PLFun S) {b c : ℝ}
    (hbc : b < c) {s t : G.M S}
    (hs : K ∩ {z | ψ.eval z ≤ c} ⊆ interior (G.VisPL s ψ))
    (ht : K ∩ {z | b ≤ ψ.eval z} ⊆ interior (G.VisPL t ψ))
    (hst : K ∩ {z | b ≤ ψ.eval z ∧ ψ.eval z ≤ c} ⊆ interior (G.Mt s t)) :
    ∃ r : G.M S, K ∩ {z | ψ.eval z ≤ c} ⊆ interior (G.Mt r s) ∧
      K ∩ {z | b ≤ ψ.eval z} ⊆ interior (G.Mt r t) :=
  glue_interior_of hG.gluingProperty ψ hbc hs ht hst

/-- Lemma 10.3.5(b), gluing along a level of a universally seen PL function over a compact set. -/
theorem glue_collar (hG : G.Hypotheses D) {C : Set (G.L S)} (hC : IsCompact C)
    {θ : G.PLFun S} (hθ : θ.IsUnivSeen) {f f₀ : ℝ} (hf : f < f₀) {s t : G.M S}
    (hs : C ∩ {z | θ.eval z ≤ f₀} ⊆ interior (G.Val s))
    (ht : C ∩ {z | f ≤ θ.eval z} ⊆ interior (G.Val t))
    (hst : C ∩ {z | θ.eval z = f} ⊆ interior (G.Mt s t)) :
    ∃ r : G.M S, C ∩ {z | θ.eval z ≤ f} ⊆ interior (G.Mt r s) ∧
      C ∩ {z | f ≤ θ.eval z} ⊆ interior (G.Mt r t) := by
  have hA : IsCompact (C ∩ {z | f ≤ θ.eval z}) :=
    hC.inter_right (isClosed_le continuous_const θ.continuous_eval)
  obtain ⟨d, hd, hdN⟩ := exists_pos_sublevel_subset (f := fun z => θ.eval z - f) hA
    isOpen_interior (θ.continuous_eval.sub continuous_const).continuousOn
    (fun z hz => hst ⟨hz.1.1, le_antisymm (by linarith [show θ.eval z - f ≤ 0 from hz.2])
      hz.1.2⟩)
  set c := min (f + d / 2) f₀ with hc
  have hfc : f < c := lt_min (by linarith) hf
  have hcf₀ : c ≤ f₀ := min_le_right _ _
  have hcd : c ≤ f + d / 2 := min_le_left _ _
  obtain ⟨r, hr1, hr2⟩ := glue_interior hG (K := C) θ hfc (s := s) (t := t)
    (fun z hz => hθ.interior_val_subset s (hs ⟨hz.1, le_trans hz.2 hcf₀⟩))
    (fun z hz => hθ.interior_val_subset t (ht hz))
    (fun z hz => hdN ⟨⟨hz.1, hz.2.1⟩, by
      show θ.eval z - f ≤ d
      linarith [hz.2.2]⟩)
  exact ⟨r, fun z hz => hr1 ⟨hz.1, le_trans hz.2 hfc.le⟩, hr2⟩

end PatchingSystem

end Patching

end Singularity
