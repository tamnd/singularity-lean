/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Scheme.PatchingChains
import Mathlib.Topology.Maps.Basic
import Mathlib.Data.Fin.VecNotation

/-!
# Points that stay in the fundamental locus

Volume 9 of the handbook, Section 3.70 on the gluing with control, in topological form. Let `f : X' → X` be a continuous closed map, for example a proper birational morphism `V_2' → V_2` of models. Let `L` be a set in `X` and `L' = f ⁻¹' L`, as in Lemma 3.67.2. Let `ξ` be a point of the fundamental locus `Φ'` of the new model, the union of the sets `Γ' i`. If the closure of `f ξ` meets `L`, and the closure of `ξ` contains a point `b` of `A' \ U'`, then the condition (A^w) fails for the new model. In the geometric application `ξ` is the point over a point that is not reachable by blowups along regular centres; that step is algebraic and is not in this file.

The main results are these.

* `closure_singleton_inter_preimage_nonempty_iff`: the closure of `ξ` meets `f ⁻¹' L` if and only if the closure of `f ξ` meets `L`. This is Lemma 3.67.7 in topological form.
* `not_weakPatching_of_mem_closure`: a point of `Φ'` whose closure meets `L` and `A \ U` breaks (A^w). The closure of the point need not be a component.
* `mem_closure_singleton_of_injOn`: if `f` is injective and open over an open set `W`, then a point over a point of `W` in the closure of `f ξ` lies in the closure of `ξ`.
* `not_weakPatching_of_iso_near`: the three steps together. This is the topological core of the permanence lemma of the section.
* `f13_columns_incomparable`: for the cone `F₁₃` of Construction 3.24.19, no column of the matrix with the rows `(0,1,3)` and `(2,1,0)` dominates another column. By the criterion for first centres of the section, the local ring at the generic point of `V(F₁₃)` then dominates no monoidal transform with a regular centre.

## The proof

A closed continuous map sends the closure of `{ξ}` onto the closure of `{f ξ}`. An open set that contains a point of the closure of `{ξ}` contains `ξ`, so an open set `V` as in (A^w) contains `ξ`, the closure of `{ξ}` lies in the closure of `Φ' ∩ V`, and the point `b` must lie in `V ⊆ U`.

## The choices

The statements are topological. No scheme, valuation or blowup appears. The isomorphism of `f` over `W` enters only through injectivity and openness over `W`. The file does not prove (A^w) or its failure for any model.
-/

namespace Singularity

variable {X X' : Type*} [TopologicalSpace X] [TopologicalSpace X']

/-- Lemma 3.67.7 in topological form: for a continuous closed map `f`, the closure of `ξ` meets
`f ⁻¹' L` if and only if the closure of `f ξ` meets `L`. -/
theorem closure_singleton_inter_preimage_nonempty_iff {f : X' → X} (hf : Continuous f)
    (hfc : IsClosedMap f) (L : Set X) (ξ : X') :
    (closure ({ξ} : Set X') ∩ f ⁻¹' L).Nonempty ↔ (closure ({f ξ} : Set X) ∩ L).Nonempty := by
  have h : f '' closure ({ξ} : Set X') = closure {f ξ} := by
    rw [← hfc.closure_image_eq_of_continuous hf, Set.image_singleton]
  constructor
  · rintro ⟨w, hw, hwL⟩
    exact ⟨f w, h ▸ Set.mem_image_of_mem f hw, hwL⟩
  · rintro ⟨y, hy, hyL⟩
    rw [← h] at hy
    obtain ⟨w, hw, rfl⟩ := hy
    exact ⟨w, hw, hyL⟩

/-- A point `ξ` of the union of the sets `Γ i`, whose closure meets `L` and contains a point of
`A \ U`, breaks the condition (A^w). This is a bad chain of length 0 through the closure of `ξ`. -/
theorem not_weakPatching_of_mem_closure {ι : Type*} {A U L : Set X'} {Γ : ι → Set X'} {ξ b : X'}
    (hξ : ξ ∈ ⋃ i, Γ i) (hL : (closure ({ξ} : Set X') ∩ L).Nonempty)
    (hb : b ∈ closure ({ξ} : Set X')) (hbA : b ∈ A) (hbU : b ∉ U) :
    ¬ WeakPatching A U L Γ := by
  rintro ⟨V, hVo, hLV, hVU, hcl⟩
  obtain ⟨p, hp, hpL⟩ := hL
  have hξV : ξ ∈ V := mem_of_mem_closure_singleton hVo hp (hLV hpL)
  have hsub : closure ({ξ} : Set X') ⊆ closure ((⋃ i, Γ i) ∩ V) :=
    closure_mono (Set.singleton_subset_iff.mpr ⟨hξ, hξV⟩)
  exact hbU (hVU (hcl ⟨hsub hb, hbA⟩))

/-- If `f` is injective on `f ⁻¹' W` and maps open sets inside `f ⁻¹' W` to open sets, with `W`
open, then a point `b'` over a point of `W` in the closure of `f ξ` lies in the closure of `ξ`. -/
theorem mem_closure_singleton_of_injOn {f : X' → X} {W : Set X}
    (hinj : Set.InjOn f (f ⁻¹' W))
    (hopen : ∀ O : Set X', IsOpen O → IsOpen (f '' (O ∩ f ⁻¹' W)))
    {ξ b' : X'} (hb'W : f b' ∈ W) (hb' : f b' ∈ closure ({f ξ} : Set X)) :
    b' ∈ closure ({ξ} : Set X') := by
  rw [mem_closure_iff]
  intro O hO hb'O
  have hmem : f b' ∈ f '' (O ∩ f ⁻¹' W) := ⟨b', ⟨hb'O, hb'W⟩, rfl⟩
  obtain ⟨o, ⟨hoO, hoW⟩, hfo⟩ := mem_of_mem_closure_singleton (hopen O hO) hb' hmem
  have hξW : ξ ∈ f ⁻¹' W := by
    show f ξ ∈ W
    exact hfo ▸ hoW
  have hoξ : o = ξ := hinj hoW hξW hfo
  exact ⟨ξ, hoξ ▸ hoO, rfl⟩

/-- The topological core of the permanence lemma. Let `f` be continuous and closed, injective and
open over an open set `W`. Let `ξ` be a point of the union of the sets `Γ' i`, such that the closure
of `f ξ` meets `L`, and let `b'` be a point of `A' \ U'` over a point of `W` in the closure of
`f ξ`. Then (A^w) fails for `A'`, `U'`, `f ⁻¹' L` and the sets `Γ' i`. -/
theorem not_weakPatching_of_iso_near {ι : Type*} {f : X' → X} (hf : Continuous f)
    (hfc : IsClosedMap f) {W : Set X} (hinj : Set.InjOn f (f ⁻¹' W))
    (hopen : ∀ O : Set X', IsOpen O → IsOpen (f '' (O ∩ f ⁻¹' W)))
    {A' U' : Set X'} {L : Set X} {Γ' : ι → Set X'} {ξ b' : X'}
    (hξ : ξ ∈ ⋃ i, Γ' i) (hL : (closure ({f ξ} : Set X) ∩ L).Nonempty)
    (hb'W : f b' ∈ W) (hb' : f b' ∈ closure ({f ξ} : Set X)) (hbA : b' ∈ A') (hbU : b' ∉ U') :
    ¬ WeakPatching A' U' (f ⁻¹' L) Γ' :=
  not_weakPatching_of_mem_closure hξ
    ((closure_singleton_inter_preimage_nonempty_iff hf hfc L ξ).mpr hL)
    (mem_closure_singleton_of_injOn hinj hopen hb'W hb') hbA hbU

/-- For the cone `F₁₃ = ⟨(0,1,3), (2,1,0)⟩` of Construction 3.24.19, no column of the matrix with
these rows dominates another column in both entries. So each set `L_l` of the criterion for first
centres is `{l}`. -/
theorem f13_columns_incomparable :
    ∀ l i : Fin 3, (![0, 1, 3] : Fin 3 → ℕ) l ≤ ![0, 1, 3] i →
      (![2, 1, 0] : Fin 3 → ℕ) l ≤ ![2, 1, 0] i → i = l := by
  decide

end Singularity
