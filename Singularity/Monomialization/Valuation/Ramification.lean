/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.GroupTheory.PGroup
import Mathlib.RingTheory.Valuation.RamificationGroup
import Singularity.Monomialization.Valuation.Fundamental

/-!
# Decomposition, inertia and ramification groups, and the main theorem of ramification theory

Definition 4.5.2 and Theorem 4.5.3 of Volume 10 of the handbook. Let `L / K` be an extension and `w` a valuation of `L`. The decomposition group `G^Z` is the group of the `K`-automorphisms `σ` of `L` with `σ O_w = O_w`, and the inertia group `G^T` is the group of the `σ ∈ G^Z` with `w(σ a - a) > 0` for all `a ∈ O_w`. The ramification group `G^V` is the group of the `K`-automorphisms `σ` of `L` with `w(σ a - a) > w(a)` for all `a ∈ L^×`, and `G^V ⊆ G^T ⊆ G^Z`. The fixed fields are the decomposition field `K^Z`, the inertia field `K^T` and the ramification field `K^V`, with `K^Z ⊆ K^T ⊆ K^V`. Over a henselian field, Theorem 4.5.3 cuts a finite Galois extension `L / K` at `K^V`: the extension `K^V / K` is defectless, and `L / K^V` has `p`-power degree, `p`-power index of value groups and a purely inseparable residue extension.

## Main definitions

* `ValuationSubring.decompositionSubgroup K W` (Mathlib): the decomposition group `G^Z` of Definition 4.5.2.
* `Singularity.Monomialization.inertiaGroup K W`: the inertia group `G^T`, Mathlib's `ValuationSubring.inertiaSubgroup` as a subgroup of the `K`-automorphisms of `L`.
* `Singularity.Monomialization.ramificationGroup K W`: the ramification group `G^V`.
* `Singularity.Monomialization.decompositionField K W`, `Singularity.Monomialization.inertiaField K W` and `Singularity.Monomialization.ramificationField K W`: the fixed fields `K^Z`, `K^T` and `K^V`.

## Main results

* `Singularity.Monomialization.mem_inertiaGroup_iff`: `σ ∈ G^T` if and only if `σ ∈ G^Z` and `w(σ a - a) > 0` for all `a ∈ O_w`.
* `Singularity.Monomialization.ramificationGroup_le_inertiaGroup` and `Singularity.Monomialization.inertiaGroup_le_decompositionSubgroup`: `G^V ⊆ G^T ⊆ G^Z`.
* `Singularity.Monomialization.decompositionField_le_inertiaField` and `Singularity.Monomialization.inertiaField_le_ramificationField`: `K^Z ⊆ K^T ⊆ K^V`.

## Named inputs

* `Singularity.Monomialization.RamificationTheory`: the parts of Theorem 4.5.3, the main theorem of ramification theory, that Corollaries 4.5.4 and 4.5.5 use. The book cites it as Appendix A.4.12 [EP, Theorems 5.2.7, 5.2.9 and 5.3.3].

## Choices

Valuations are multiplicative here, so `w(σ a - a) > w(a)` reads `W.valuation (σ a - a) < W.valuation a`. The book asks for `σ ∈ G^Z` in Definition 4.5.2. This follows from the condition: `w(σ a - a) > w(a)` gives `w(σ a) = w(a)`, so `σ` maps `O_w` onto `O_w`. The decomposition group `G^Z` is Mathlib's `ValuationSubring.decompositionSubgroup`, the stabilizer of `O_w`. Mathlib's `ValuationSubring.inertiaSubgroup` is the kernel of the action of `G^Z` on the residue field, a subgroup of `G^Z`. Its image in the `K`-automorphisms of `L` is `G^T`: `σ` fixes the residue of `a ∈ O_w` exactly when `σ a - a` lies in the maximal ideal, that is `w(σ a - a) > 0`.
-/

open IsLocalRing

open scoped Pointwise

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


/-- **Definition 4.5.2, the inertia group** `G^T`: the `σ ∈ G^Z` with `w(σ a - a) > 0` for all `a ∈ O_w`, that is, the `σ` of the decomposition group `G^Z` that act trivially on the residue field. It is Mathlib's `ValuationSubring.inertiaSubgroup`, a subgroup of `G^Z`, viewed as a subgroup of the group of `K`-automorphisms of `L`. -/
noncomputable def inertiaGroup (W : ValuationSubring L) : Subgroup (L ≃ₐ[K] L) :=
  (W.inertiaSubgroup K).map (W.decompositionSubgroup K).subtype

/-- The inertia group `G^T` lies in the decomposition group `G^Z`. -/
theorem inertiaGroup_le_decompositionSubgroup (W : ValuationSubring L) :
    inertiaGroup K W ≤ W.decompositionSubgroup K :=
  Subgroup.map_subtype_le _

/-- Membership in the inertia group `G^T`, as in Definition 4.5.2: `σ ∈ G^Z` and `w(σ a - a) > 0` for all `a ∈ O_w`. In multiplicative notation, `W.valuation (σ a - a) < 1`. -/
theorem mem_inertiaGroup_iff {W : ValuationSubring L} {σ : L ≃ₐ[K] L} :
    σ ∈ inertiaGroup K W ↔
      σ ∈ W.decompositionSubgroup K ∧ ∀ a ∈ W, W.valuation (σ a - a) < 1 := by
  have key : ∀ (τ : W.decompositionSubgroup K) (a : W),
      τ • residue W a = residue W a ↔ W.valuation ((τ : L ≃ₐ[K] L) a - a) < 1 := fun τ a => by
    rw [← ResidueField.residue_smul, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff,
      ValuationSubring.valuation_lt_one_iff]
    rfl
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    refine ⟨τ.2, fun a ha => (key τ ⟨a, ha⟩).1 ?_⟩
    exact congrArg (fun f : ResidueField W ≃+* ResidueField W => f (residue W ⟨a, ha⟩))
      (MonoidHom.mem_ker.1 hτ)
  · rintro ⟨hσ, h⟩
    refine ⟨⟨σ, hσ⟩, MonoidHom.mem_ker.2 (RingEquiv.ext fun r => ?_), rfl⟩
    obtain ⟨a, rfl⟩ := residue_surjective r
    exact (key ⟨σ, hσ⟩ a).2 (h a a.2)

/-- `G^V ⊆ G^T`: an element of the ramification group maps `O_w` onto `O_w`, and for `a ∈ O_w` it has `w(σ a - a) > w(a) ≥ 0`. -/
theorem ramificationGroup_le_inertiaGroup (W : ValuationSubring L) :
    ramificationGroup K W ≤ inertiaGroup K W := by
  intro σ hσ
  have hval : ∀ τ ∈ ramificationGroup K W, ∀ a : L, W.valuation (τ a) = W.valuation a :=
    fun τ hτ a => by
      by_cases ha : a = 0
      · rw [ha, map_zero]
      · exact Valuation.map_eq_of_sub_lt _ (hτ a ha)
  refine (mem_inertiaGroup_iff K).2 ⟨?_, fun a ha => ?_⟩
  · refine MulAction.mem_stabilizer_iff.2 (SetLike.ext fun x => ?_)
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, ← W.valuation_le_one_iff,
      ← W.valuation_le_one_iff]
    exact iff_of_eq (congrArg (· ≤ 1) (hval _ (inv_mem hσ) x))
  · by_cases ha0 : a = 0
    · rw [ha0, map_zero, sub_zero, map_zero]
      exact zero_lt_one
    · exact (hσ a ha0).trans_le ((W.valuation_le_one_iff _).2 ha)

/-- **Definition 4.5.2, the decomposition field** `K^Z`: the fixed field of the decomposition group `G^Z`, Mathlib's `ValuationSubring.decompositionSubgroup`. -/
def decompositionField (W : ValuationSubring L) : IntermediateField K L :=
  IntermediateField.fixedField (W.decompositionSubgroup K)

/-- **Definition 4.5.2, the inertia field** `K^T`: the fixed field of the inertia group `G^T`. -/
noncomputable def inertiaField (W : ValuationSubring L) : IntermediateField K L :=
  IntermediateField.fixedField (inertiaGroup K W)

/-- `K^Z ⊆ K^T`, since `G^T ⊆ G^Z`. -/
theorem decompositionField_le_inertiaField (W : ValuationSubring L) :
    decompositionField K W ≤ inertiaField K W :=
  IntermediateField.fixedField_antitone (inertiaGroup_le_decompositionSubgroup K W)

/-- `K^T ⊆ K^V`, since `G^V ⊆ G^T`. -/
theorem inertiaField_le_ramificationField (W : ValuationSubring L) :
    inertiaField K W ≤ ramificationField K W :=
  IntermediateField.fixedField_antitone (ramificationGroup_le_inertiaGroup K W)

end Group

/-- **Theorem 4.5.3, the main theorem of ramification theory**, in the form that Corollaries 4.5.4 and 4.5.5 use. Let `(K, v)` be a henselian valued field with residue characteristic exponent `p`, let `L / K` be a finite Galois extension, and let `w` be the extension of `v` to `L`. Let `K^V` be the ramification field of `w`. Then:

* `K^V / K` is defectless. This is parts (c) and (d), `d(K^T / K) = 1` and `d(K^V / K^T) = 1`, combined by Proposition 4.4.5.
* `[L : K^V]` is a power of `p`, `Γ_w / Γ_{K^V}` is a `p`-group, and `κ_w` is purely inseparable over the residue field of `K^V`. This is part (e).
* `Γ_{K^V} / Γ_v` has order prime to `p`, and the residue field of `K^V` is separable over `κ_v`. This is parts (c) and (d): `Γ_{K^V} / Γ_v` is the prime to `p` part of `Γ_w / Γ_v`, and the residue field of `K^V` is the separable closure of `κ_v` in `κ_w`. The value groups and residue fields are taken inside `Γ_w` and `κ_w`, as `valueGroupImage` and `residueImage`.

The book cites the theorem as Appendix A.4.12 [EP, Theorems 5.2.7, 5.2.9 and 5.3.3]. Mathlib does not have the ramification theory of a henselian field. This is a definition of a proposition. -/
def RamificationTheory : Prop :=
  ∀ (K L : Type u) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    (V : ValuationSubring K), IsHenselian V → ∀ (p : ℕ) [ExpChar (ResidueField V) p]
    (W : ValuationSubring L), IsExtension V W →
      IsDefectlessExtension K (W.comap (algebraMap (ramificationField K W) L)) ∧
      (∃ a : ℕ, Module.finrank (ramificationField K W) L = p ^ a) ∧
      IsPGroup p (W.ValueGroupˣ ⧸ valueGroupImage (ramificationField K W) W) ∧
      IsPurelyInseparable (residueImage (ramificationField K W) W) (ResidueField W) ∧
      Nat.Coprime ((valueGroupImage K W).relIndex (valueGroupImage (ramificationField K W) W)) p ∧
      ∀ x ∈ residueImage (ramificationField K W) W, IsSeparable (residueImage K W) x

end Singularity.Monomialization
