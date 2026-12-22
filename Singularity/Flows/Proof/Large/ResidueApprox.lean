/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Large.Residue
import Singularity.Flows.Proof.Level.Isometric.BaseChange

/-!
# Best approximation along a family with independent residues

For the distance reduction for additive systems (item F33 of the plan for the proof of Statement F,
track T-D), elements are approximated in the `K'`-span of a finite family whose residues are
linearly independent over the residue field of `K'`.

Such a family of units is orthonormal over `K'`: `|∑ a_i b_i| = max_i |a_i|`. Indeed, after
dividing by a coefficient of largest absolute value, the residue of the sum is a combination of the
residues of the `b_i` with a coefficient `1`, so it is not zero. Over a spherically complete `K'`,
orthonormality gives a best approximation in the span. A family of nonzero elements is reduced to
this case by dividing each `b_i` by an element of `K'` of the same absolute value.

## Main results

* `Singularity.LargeField.valuation_sum_mul_eq_rowNorm`: the family is orthonormal.
* `Singularity.LargeField.exists_best_approx_of_linearIndependent_res`: best approximation.
* `Singularity.LargeField.exists_best_approx_of_linearIndependent_res_div`: the scaled form.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

namespace Singularity.LargeField

open Model

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0} {K' : Subfield P} {r : ℕ}

/-- **Independent residues give orthonormality.** A family of units of `P` whose residues are
linearly independent over the residue field of `K'` is orthonormal over `K'`. -/
theorem valuation_sum_mul_eq_rowNorm {b : Fin r → P} (hb : ∀ i, w (b i) = 1)
    (hli : LinearIndependent (resSubfield w K') fun i => res w (b i)) (a : Fin r → K') :
    w (∑ i, (a i : P) * b i) = rowNorm (w.comap K'.subtype) a := by
  refine le_antisymm (w.map_sum_le fun i _ => ?_) ?_
  · rw [map_mul, hb i, mul_one]
    exact valuation_le_rowNorm (w := w.comap K'.subtype) a i
  rcases isEmpty_or_nonempty (Fin r) with hr | hr
  · rw [rowNorm_eq_zero_iff.2 (Subsingleton.elim _ _)]
    exact zero_le
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max fun i => w (a i : P)
  refine ((rowNorm_le_iff (w := w.comap K'.subtype) (x := a)).2 fun i => by
    rw [Valuation.comap_apply]
    exact hi₀ i).trans ?_
  by_cases h0 : (a i₀ : P) = 0
  · rw [h0, map_zero]
    exact zero_le
  have hc : ∀ i, w ((a i : P) / a i₀) ≤ 1 := fun i => by
    rw [map_div₀, div_le_one₀ (pos_iff_ne_zero.2 ((w.ne_zero_iff).2 h0))]
    exact hi₀ i
  have hm : ∀ i ∈ Finset.univ, w ((a i : P) / a i₀ * b i) ≤ 1 := fun i _ => by
    rw [map_mul, hb i, mul_one]
    exact hc i
  have hsum : w (∑ i, (a i : P) / a i₀ * b i) = 1 := by
    refine (res_ne_zero_iff (w.map_sum_le hm)).1 fun hz => ?_
    rw [res_sum _ hm] at hz
    have h1 : res w ((a i₀ : P) / a i₀) = 0 := congrArg Subtype.val
      (Fintype.linearIndependent_iff.1 hli (fun i => ⟨res w ((a i : P) / a i₀),
        mem_resSubfield.2 ⟨_, K'.div_mem (a i).2 (a i₀).2, hc i, rfl⟩⟩)
        (by rw [← hz]; exact Finset.sum_congr rfl fun i _ => (res_mul (hc i) (hb i).le).symm) i₀)
    rw [div_self h0, res_one] at h1
    exact one_ne_zero h1
  have hsplit : ∑ i, (a i : P) * b i = a i₀ * ∑ i, (a i : P) / a i₀ * b i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by field_simp
  exact (by rw [hsplit, map_mul, hsum, mul_one] : w (a i₀ : P) = _).le

/-- **Best approximation.** Over a spherically complete `K'`, every element of `P` has a nearest
point in the `K'`-span of a family of units with linearly independent residues. -/
theorem exists_best_approx_of_linearIndependent_res
    (hK : IsSphericallyComplete (w.comap K'.subtype)) {b : Fin r → P} (hb : ∀ i, w (b i) = 1)
    (hli : LinearIndependent (resSubfield w K') fun i => res w (b i)) (x : P) :
    ∃ z : Fin r → K', ∀ y : Fin r → K',
      w (x - ∑ i, (z i : P) * b i) ≤ w (x - ∑ i, (y i : P) * b i) :=
  exists_best_approx_of_orthonormal K'.subtype hK (valuation_sum_mul_eq_rowNorm hb hli) x

/-- **Best approximation, scaled form.** For nonzero `b_i` and `c_i ∈ K'` with `|c_i| = |b_i|`
(available when `K'` has every positive value), linear independence of the residues of the units
`b_i / c_i` is enough. -/
theorem exists_best_approx_of_linearIndependent_res_div
    (hK : IsSphericallyComplete (w.comap K'.subtype)) {b : Fin r → P} {c : Fin r → K'}
    (hc : ∀ i, w (c i : P) = w (b i)) (hb : ∀ i, b i ≠ 0)
    (hli : LinearIndependent (resSubfield w K') fun i => res w (b i / c i)) (x : P) :
    ∃ z : Fin r → K', ∀ y : Fin r → K',
      w (x - ∑ i, (z i : P) * b i) ≤ w (x - ∑ i, (y i : P) * b i) := by
  have hc0 : ∀ i, (c i : P) ≠ 0 := fun i h =>
    hb i ((w.zero_iff).1 (by rw [← hc i, h, map_zero]))
  obtain ⟨z, hz⟩ := exists_best_approx_of_linearIndependent_res hK (b := fun i => b i / c i)
    (fun i => by rw [map_div₀, hc i, div_self ((w.ne_zero_iff).2 (hb i))]) hli x
  refine ⟨fun i => z i / c i, fun y => ?_⟩
  have e₁ : ∑ i, ((z i / c i : K') : P) * b i = ∑ i, (z i : P) * (b i / c i) :=
    Finset.sum_congr rfl fun i _ => by
      rw [Subfield.coe_div]
      ring
  have e₂ : ∑ i, (y i : P) * b i = ∑ i, ((y i * c i : K') : P) * (b i / c i) :=
    Finset.sum_congr rfl fun i _ => by
      rw [Subfield.coe_mul]
      field_simp [hc0 i]
  rw [e₁, e₂]
  exact hz _

end Singularity.LargeField
