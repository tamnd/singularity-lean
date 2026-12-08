/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.GroupTheory.PGroup
import Singularity.Monomialization.Valuation.Fundamental

/-!
# The ramification group and the main theorem of ramification theory

Definition 4.5.2 and Theorem 4.5.3 of Volume 10 of the handbook. Let `L / K` be an extension and `w` a valuation of `L`. The ramification group `G^V` is the group of the `K`-automorphisms `σ` of `L` with `w(σ a - a) > w(a)` for all `a ∈ L^×`, and the ramification field `K^V` is its fixed field. Over a henselian field, Theorem 4.5.3 cuts a finite Galois extension `L / K` at `K^V`: the extension `K^V / K` is defectless, and `L / K^V` has `p`-power degree, `p`-power index of value groups and a purely inseparable residue extension.

## Main definitions

* `Singularity.Monomialization.ramificationGroup K W`: the ramification group `G^V` of Definition 4.5.2.
* `Singularity.Monomialization.ramificationField K W`: the ramification field `K^V`, the fixed field of `G^V`.

## Named inputs

* `Singularity.Monomialization.RamificationTheory`: the parts of Theorem 4.5.3, the main theorem of ramification theory, that Corollary 4.5.5 uses. The book cites it as Appendix A.4.12 [EP, Theorems 5.2.7, 5.2.9 and 5.3.3].

## Choices

Valuations are multiplicative here, so `w(σ a - a) > w(a)` reads `W.valuation (σ a - a) < W.valuation a`. The book asks for `σ ∈ G^Z` in Definition 4.5.2. This follows from the condition: `w(σ a - a) > w(a)` gives `w(σ a) = w(a)`, so `σ` maps `O_w` onto `O_w`. The decomposition group `G^Z` and the inertia group `G^T` are Mathlib's `ValuationSubring.decompositionSubgroup` and `ValuationSubring.inertiaSubgroup`.
-/

open IsLocalRing

universe u v

namespace Singularity.Monomialization

section Group

variable (K : Type u) {L : Type v} [Field K] [Field L] [Algebra K L]

/-- **Definition 4.5.2, the ramification group** `G^V` of a valuation `w` of `L` over `K`: the `K`-automorphisms `σ` of `L` with `w(σ a - a) > w(a)` for all `a ∈ L^×`. In multiplicative notation, `W.valuation (σ a - a) < W.valuation a`. -/
def ramificationGroup (W : ValuationSubring L) : Subgroup (L ≃ₐ[K] L) where
  carrier := {σ | ∀ a : L, a ≠ 0 → W.valuation (σ a - a) < W.valuation a}
  mul_mem' {σ τ} hσ hτ a ha := by
    have hτa : W.valuation (τ a) = W.valuation a := Valuation.map_eq_of_sub_lt _ (hτ a ha)
    have hτ0 : τ a ≠ 0 := (map_ne_zero τ).mpr ha
    have : (σ * τ) a - a = (σ (τ a) - τ a) + (τ a - a) := by
      rw [AlgEquiv.mul_apply]
      ring
    rw [this]
    exact Valuation.map_add_lt _ (hτa ▸ hσ (τ a) hτ0) (hτ a ha)
  one_mem' a ha := by
    rw [AlgEquiv.one_apply, sub_self, map_zero]
    exact (Valuation.pos_iff _).mpr ha
  inv_mem' {σ} hσ a ha := by
    have hb : σ (σ⁻¹ a) = a := by rw [AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply]
    have hb0 : σ⁻¹ a ≠ 0 := fun h => ha (by rw [← hb, h, map_zero])
    have h := hσ _ hb0
    rw [hb] at h
    rw [Valuation.map_sub_swap, Valuation.map_eq_of_sub_lt _ h]
    exact h

/-- Membership in the ramification group `G^V`, unfolded. -/
theorem mem_ramificationGroup_iff {W : ValuationSubring L} {σ : L ≃ₐ[K] L} :
    σ ∈ ramificationGroup K W ↔ ∀ a : L, a ≠ 0 → W.valuation (σ a - a) < W.valuation a :=
  Iff.rfl

/-- **Definition 4.5.2, the ramification field** `K^V`: the fixed field of the ramification group `G^V`. -/
def ramificationField (W : ValuationSubring L) : IntermediateField K L :=
  IntermediateField.fixedField (ramificationGroup K W)

end Group

/-- **Theorem 4.5.3, the main theorem of ramification theory**, in the form that Corollary 4.5.5 uses. Let `(K, v)` be a henselian valued field with residue characteristic exponent `p`, let `L / K` be a finite Galois extension, and let `w` be the extension of `v` to `L`. Let `K^V` be the ramification field of `w`. Then:

* `K^V / K` is defectless. This is parts (c) and (d), `d(K^T / K) = 1` and `d(K^V / K^T) = 1`, combined by Proposition 4.4.5.
* `[L : K^V]` is a power of `p`, `Γ_w / Γ_{K^V}` is a `p`-group, and `κ_w` is purely inseparable over the residue field of `K^V`. This is part (e).

The book cites the theorem as Appendix A.4.12 [EP, Theorems 5.2.7, 5.2.9 and 5.3.3]. Mathlib does not have the ramification theory of a henselian field. This is a definition of a proposition. -/
def RamificationTheory : Prop :=
  ∀ (K L : Type u) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    (V : ValuationSubring K), IsHenselian V → ∀ (p : ℕ) [ExpChar (ResidueField V) p]
    (W : ValuationSubring L), IsExtension V W →
      IsDefectlessExtension K (W.comap (algebraMap (ramificationField K W) L)) ∧
      (∃ a : ℕ, Module.finrank (ramificationField K W) L = p ^ a) ∧
      IsPGroup p (W.ValueGroupˣ ⧸ valueGroupImage (ramificationField K W) W) ∧
      IsPurelyInseparable (residueImage (ramificationField K W) W) (ResidueField W)

end Singularity.Monomialization
