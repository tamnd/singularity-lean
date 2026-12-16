/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Statements.StableChart

/-!
# Group laws of torus flows and near flows

This file proves Lemma 20.2.8 of Volume 10. A generic flow `g` over `(L, a)` has a group law with constant `c` (Definition 20.2.7, `Charts.HasGroupLaw`) when moving the inclusion of `L` by `a'` and then by `a''` is near moving it by `a' *_c a'' = (a'_i + a''_i + c_i a'_i a''_i)_i`.

## Main results

* `Charts.IsTorusFlow.moves_eqOn`, `Charts.IsTorusFlow.hasGroupLaw`: Lemma 20.2.8(a). A torus flow for `T_i` over `L₀` with `g(T_i) = T_i (1 + a_l)` has the group law on `L = L₀(T)` with constant `e_l`, and in fact the two moves agree on `L`.
* `Charts.areNear_of_moves`, `Charts.hasGroupLaw_of_near`: Lemma 20.2.8(b). If `|g(f) - f| ≤ ϑ |f|` on `L` for some `ϑ < 1`, the moves are near whatever the constant, so `g` has the group law with constant `0`.

## The choices

Neither part uses that `(a', a'')` is a Gauss tuple, nor that `g` is a generic flow: part (a) uses only the torus flow conditions, and part (b) only the bound on `L`. The constant `e_l` is `Pi.single l 1`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity

namespace Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- Lemma 20.2.8(a) of Volume 10: for a torus flow `g` for `T_i` over `L₀` with `g(T_i) = T_i (1 + a_l)`, moving the inclusion of `L = L₀(T)` by `a'` and then by `a''` agrees on `L` with moving it by `a' *_{e_l} a''`. -/
theorem IsTorusFlow.moves_eqOn {L₀ : IntermediateField k (HahnSeries ℝ κ)} {j N : ℕ}
    {T : Fin j → HahnSeries ℝ κ} {i : Fin j} {a : Fin N → HahnSeries ℝ κ}
    {g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ} (hg : IsTorusFlow L₀ T i a g) {l : Fin N}
    (hl : g (T i) = T i * (1 + a l)) {a' a'' : Fin N → HahnSeries ℝ κ}
    {Q₁ Q₂ Q₃ : HahnSeries ℝ κ → HahnSeries ℝ κ} (h₁ : Moves (adjoinTuple L₀ T) a g id a' Q₁)
    (h₂ : Moves (adjoinTuple L₀ T) a g Q₁ a'' Q₂)
    (h₃ : Moves (adjoinTuple L₀ T) a g id
      (fun m => a' m + a'' m + (Pi.single l 1 : Fin N → HahnSeries ℝ κ) m * a' m * a'' m) Q₃) :
    ∀ f ∈ adjoinTuple L₀ T, Q₂ f = Q₃ f := by
  obtain ⟨j₁, -, hj₁, ha₁, hQ₁⟩ := h₁
  obtain ⟨j₂, -, hj₂, ha₂, hQ₂⟩ := h₂
  obtain ⟨j₃, -, hj₃, ha₃, hQ₃⟩ := h₃
  have hL₀ : ∀ f ∈ L₀, f ∈ adjoinTuple L₀ T := fun f hf =>
    IntermediateField.subset_adjoin k _ (Or.inl hf)
  have hT : ∀ i', T i' ∈ adjoinTuple L₀ T := fun i' =>
    IntermediateField.subset_adjoin k _ (Or.inr ⟨i', rfl⟩)
  let φ : HahnSeries ℝ κ →+* HahnSeries ℝ κ :=
    (j₂ : HahnSeries ℝ κ →+* HahnSeries ℝ κ).comp (g : HahnSeries ℝ κ →+* HahnSeries ℝ κ)
  let ψ : HahnSeries ℝ κ →+* HahnSeries ℝ κ :=
    (j₃ : HahnSeries ℝ κ →+* HahnSeries ℝ κ).comp (g : HahnSeries ℝ κ →+* HahnSeries ℝ κ)
  have hfix : ∀ f ∈ adjoinTuple L₀ T, g f = f → φ f = ψ f := by
    intro f hf hgf
    change j₂ (g f) = j₃ (g f)
    rw [hgf, hj₂ f hf, hQ₁ f hf, hgf, hj₁ f hf, hj₃ f hf]
  have hS : Set.EqOn φ ψ
      (Set.range (algebraMap k (HahnSeries ℝ κ)) ∪ ((L₀ : Set (HahnSeries ℝ κ)) ∪ Set.range T)) := by
    rintro x (⟨c, rfl⟩ | hx | ⟨i', rfl⟩)
    · exact hfix _ (hL₀ _ (L₀.algebraMap_mem c)) (hg.1 _ (L₀.algebraMap_mem c))
    · exact hfix _ (hL₀ _ hx) (hg.1 _ hx)
    · by_cases hi : i' = i
      · subst hi
        change j₂ (g (T i')) = j₃ (g (T i'))
        rw [hl, map_mul, map_mul, map_add, map_add, map_one, map_one, hj₂ _ (hT _), hQ₁ _ (hT _),
          hl, map_mul, map_add, map_one, hj₁ _ (hT _), ha₁, ha₂, hj₃ _ (hT _), ha₃]
        simp only [id, Pi.single_eq_same]
        ring
      · exact hfix _ (hT i') (hg.2.2 i' hi)
  intro f hf
  have hf' : f ∈ Subfield.closure
      (Set.range (algebraMap k (HahnSeries ℝ κ)) ∪ ((L₀ : Set (HahnSeries ℝ κ)) ∪ Set.range T)) := by
    rw [← IntermediateField.adjoin_toSubfield]
    exact hf
  rw [hQ₂ f hf, hQ₃ f hf]
  exact RingHom.eqOn_field_closure hS hf'

/-- Lemma 20.2.8(a) of Volume 10: a torus flow for `T_i` over `L₀` has the group law on `L₀(T)`, with the constant `e_l` for `g(T_i) = T_i (1 + a_l)`. -/
theorem IsTorusFlow.hasGroupLaw {L₀ : IntermediateField k (HahnSeries ℝ κ)} {j N : ℕ}
    {T : Fin j → HahnSeries ℝ κ} {i : Fin j} {a : Fin N → HahnSeries ℝ κ}
    {g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ} (hg : IsTorusFlow L₀ T i a g) :
    HasGroupLaw (adjoinTuple L₀ T) a g := by
  obtain ⟨l, hl⟩ := hg.2.1
  refine ⟨(Pi.single l 1 : Fin N → HahnSeries ℝ κ), fun m => ?_, fun m => ?_,
    fun a' a'' _ Q₁ Q₂ Q₃ h₁ h₂ h₃ => ⟨0, zero_lt_one, fun f hf => ?_⟩⟩
  · rw [Pi.single_apply]
    split_ifs
    · exact (adjoinTuple L₀ T).one_mem
    · exact (adjoinTuple L₀ T).zero_mem
  · rw [Pi.single_apply]
    split_ifs <;> simp
  · rw [IsTorusFlow.moves_eqOn hg hl h₁ h₂ h₃ f hf, sub_self, map_zero]
    exact zero_le

/-- Lemma 20.2.8(b) of Volume 10: if `|g(f) - f| ≤ ϑ |f|` on `L` with `ϑ < 1`, then moving the inclusion of `L` by `a'` and then by `a''` is near moving it by any tuple `b`. -/
theorem areNear_of_moves {L : IntermediateField k (HahnSeries ℝ κ)} {N : ℕ}
    {a : Fin N → HahnSeries ℝ κ} {g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ} {ϑ : ℝ≥0} (hϑ : ϑ < 1)
    (hg : ∀ f ∈ L, absVal (g f - f) ≤ ϑ * absVal f) {a' a'' b : Fin N → HahnSeries ℝ κ}
    {Q₁ Q₂ Q₃ : HahnSeries ℝ κ → HahnSeries ℝ κ} (h₁ : Moves L a g id a' Q₁)
    (h₂ : Moves L a g Q₁ a'' Q₂) (h₃ : Moves L a g id b Q₃) : AreNear L Q₃ Q₂ := by
  obtain ⟨j₁, hi₁, hj₁, -, hQ₁⟩ := h₁
  obtain ⟨j₂, hi₂, hj₂, -, hQ₂⟩ := h₂
  obtain ⟨j₃, hi₃, hj₃, -, hQ₃⟩ := h₃
  have key : ∀ j : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ, IsIsometric j → ∀ f ∈ L,
      absVal (j (g f) - j f) ≤ ϑ * absVal f := fun j hj f hf => by
    rw [← map_sub, hj]
    exact hg f hf
  refine ⟨ϑ, hϑ, fun f hf => ?_⟩
  have e1 : absVal (Q₁ f - f) ≤ ϑ * absVal f := by
    have := key j₁ hi₁ f hf
    rwa [hj₁ f hf, ← hQ₁ f hf] at this
  have e2 : absVal (Q₂ f - Q₁ f) ≤ ϑ * absVal f := by
    rw [hQ₂ f hf, ← hj₂ f hf]
    exact key j₂ hi₂ f hf
  have e3 : absVal (Q₃ f - f) ≤ ϑ * absVal f := by
    have := key j₃ hi₃ f hf
    rwa [hj₃ f hf, ← hQ₃ f hf] at this
  have e4 : absVal (Q₂ f - Q₃ f) ≤ ϑ * absVal f := by
    have : Q₂ f - Q₃ f = (Q₂ f - Q₁ f) + (Q₁ f - f) - (Q₃ f - f) := by ring
    rw [this]
    exact Valuation.map_sub_le _ (Valuation.map_add_le _ e2 e1) e3
  have e5 : absVal f ≤ absVal (Q₃ f) := by
    by_contra hlt
    push Not at hlt
    have hf0 : 0 < absVal f := lt_of_le_of_lt zero_le hlt
    have hmax : absVal f ≤ max (absVal (f - Q₃ f)) (absVal (Q₃ f)) := by
      simpa using Valuation.map_add absVal (f - Q₃ f) (Q₃ f)
    rcases le_max_iff.1 hmax with h | h
    · rw [Valuation.map_sub_swap] at h
      exact absurd (h.trans e3) (not_le.2 (mul_lt_of_lt_one_left hf0 hϑ))
    · exact absurd h (not_le.2 hlt)
  exact e4.trans (mul_le_mul_of_nonneg_left e5 zero_le)

/-- Lemma 20.2.8(b) of Volume 10: if `|g(f) - f| ≤ ϑ |f|` on `L` with `ϑ < 1`, then `g` has the group law with constant `0`. -/
theorem hasGroupLaw_of_near {L : IntermediateField k (HahnSeries ℝ κ)} {N : ℕ}
    {a : Fin N → HahnSeries ℝ κ} {g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ} {ϑ : ℝ≥0} (hϑ : ϑ < 1)
    (hg : ∀ f ∈ L, absVal (g f - f) ≤ ϑ * absVal f) : HasGroupLaw L a g :=
  ⟨0, fun _ => L.zero_mem, fun _ => by simp,
    fun _ _ _ _ _ _ h₁ h₂ h₃ => areNear_of_moves hϑ hg h₁ h₂ h₃⟩

end Charts

end Singularity
