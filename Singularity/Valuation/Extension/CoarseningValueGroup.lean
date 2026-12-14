/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.Extension.Coarsening
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# The value group of a coarsening

Let `V` be a valuation ring of a field `K`, with valuation `v` and value group `Γ`, and let `Δ` be a convex subgroup of `Γ`. Let `W` be the coarsening of `V` along `Δ`, as in `Singularity.Valuation.Extension.Coarsening`. This file proves the last claim of part 1 of Volume 3, Lemma 2.3.2 of the handbook: the value group of `W` is isomorphic to `Γ / Δ`.

Mathlib writes valuations multiplicatively, and the value group is the group of units `V.ValueGroupˣ`. Since `V ⊆ W`, Mathlib gives a map `ValuationSubring.mapOfLE` from the value group of `V` to the value group of `W`, with `v(x) ↦ w(x)`. We show that its map of unit groups is surjective with kernel `Δ`.

## Main results

* `Singularity.surjective_unitsMap_mapOfLE`: for `V ⊆ W`, the map of unit groups of the value groups is surjective.
* `Singularity.ker_unitsMap_mapOfLE_coarsening`: for a convex subgroup `Δ`, the kernel of this map for the coarsening is `Δ`.
* `Singularity.nonempty_mulEquiv_valueGroup_coarsening`: the value group of the coarsening is isomorphic to `Γ / Δ`.

## What is not proved

Part 2 of Lemma 2.3.2, on the valuation ring `O_v / 𝔭` of the field `W / 𝔭`, is not proved here.

## References

* [ZS2] O. Zariski, P. Samuel, Commutative Algebra, Volume II, Chapter VI, Section 10.
-/

namespace Singularity

variable {K : Type*} [Field K] (V : ValuationSubring K)

/-- **The map of value groups is surjective** (Volume 3, proof of Lemma 2.3.2, part 1 of the handbook). Let `V ⊆ W` be valuation rings of `K`. Then the map `v(x) ↦ w(x)` of the unit groups of the value groups is surjective. -/
theorem surjective_unitsMap_mapOfLE (W : ValuationSubring K) (h : V ≤ W) :
    Function.Surjective (Units.map (V.mapOfLE W h).toMonoidHom) := by
  intro u
  obtain ⟨x, hx⟩ := W.valuation_surjective (u : W.ValueGroup)
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero] at hx
    exact u.ne_zero hx.symm
  have hv0 : V.valuation x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx0
  refine ⟨Units.mk0 _ hv0, Units.ext ?_⟩
  rw [Units.coe_map, Units.val_mk0]
  exact (V.mapOfLE_valuation_apply W h x).trans hx

/-- **The kernel of the map of value groups** (Volume 3, proof of Lemma 2.3.2, part 1 of the handbook). Let `Δ` be a convex subgroup of the value group of `V`, and let `W` be the coarsening of `V` along `Δ`. Then the kernel of the map `v(x) ↦ w(x)` of the unit groups of the value groups is `Δ`. -/
theorem ker_unitsMap_mapOfLE_coarsening {H : Subgroup V.ValueGroupˣ} (hH : IsConvexSubgroup H) :
    (Units.map (V.mapOfLE (coarsening V H) (le_coarsening V H)).toMonoidHom).ker = H := by
  ext u
  rw [MonoidHom.mem_ker]
  obtain ⟨x, hx⟩ := V.valuation_surjective (u : V.ValueGroup)
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero] at hx
    exact u.ne_zero hx.symm
  have hW : (coarsening V H).valuation x = 1 ↔
      (x ∈ coarsening V H ∧ x⁻¹ ∈ coarsening V H) := by
    rw [← (coarsening V H).valuation_le_one_iff x, ← (coarsening V H).valuation_le_one_iff x⁻¹,
      map_inv₀, inv_le_one₀ ((coarsening V H).valuation.pos_iff.mpr hx0)]
    constructor
    · intro h1
      exact ⟨h1.le, h1.ge⟩
    · intro h2
      exact le_antisymm h2.1 h2.2
  have hmap : Units.map (V.mapOfLE (coarsening V H) (le_coarsening V H)).toMonoidHom u = 1 ↔
      (coarsening V H).valuation x = 1 := by
    rw [← Units.val_eq_one, Units.coe_map]
    have he : (V.mapOfLE (coarsening V H) (le_coarsening V H)).toMonoidHom (u : V.ValueGroup) =
        (coarsening V H).valuation x := by
      rw [← hx]
      exact V.mapOfLE_valuation_apply (coarsening V H) (le_coarsening V H) x
    rw [he]
  rw [hmap, hW, mem_coarsening_and_inv_mem_iff V hH hx0]
  constructor
  · rintro ⟨γ, hγ, hxγ⟩
    have hu : u = γ := Units.ext (hx.symm.trans hxγ)
    rw [hu]
    exact hγ
  · intro hu
    exact ⟨u, hu, hx⟩

/-- **The value group of the coarsening** (Volume 3, Lemma 2.3.2, part 1 of the handbook). Let `Δ` be a convex subgroup of the value group `Γ` of `V`, and let `W` be the coarsening of `V` along `Δ`. Then the value group of `W` is isomorphic to `Γ / Δ`. -/
theorem nonempty_mulEquiv_valueGroup_coarsening {H : Subgroup V.ValueGroupˣ}
    (hH : IsConvexSubgroup H) :
    Nonempty (V.ValueGroupˣ ⧸ H ≃* (coarsening V H).ValueGroupˣ) :=
  ⟨(QuotientGroup.quotientMulEquivOfEq (ker_unitsMap_mapOfLE_coarsening V hH).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _
      (surjective_unitsMap_mapOfLE V (coarsening V H) (le_coarsening V H)))⟩

end Singularity
