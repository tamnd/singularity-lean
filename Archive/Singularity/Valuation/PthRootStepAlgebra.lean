/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.Field.Subfield.Defs
import Mathlib.GroupTheory.Index

/-!
# Two algebraic facts for the step by a `p`-th root

This file proves two small facts that the handbook uses in the step by a `p`-th root (Volume 9, Section 6.11).

The first fact is on value groups. Let `Γ ⊆ Γ'` be groups with `p Γ' ⊆ Γ`, and let multiplication by `p` be injective on `Γ'`. Then the index of `p Γ'` in `Γ'` is equal to the index of `p Γ` in `Γ`. In the file `Γ'` is the group `G`, `Γ` is the subgroup `H` and `p` is a natural number `n`.

The second fact is on fields. Let `F` be a field and let `p` be a natural number. If `a` is an integer prime to `p`, then `g` is a product of a power of `g ^ a` and a `p`-th power. So a subfield of `F` that contains all `p`-th powers and `g ^ a` also contains `g`. This is the statement `F^p(g^a) = F^p(g)` of the handbook when `p` does not divide `a`.

## Main definitions

None.

## Main results

* `Singularity.index_range_nsmul_eq_relIndex_map`: if multiplication by `n` is injective on `G` and `n • g ∈ H` for each `g`, then the index of `n G` in `G` is the index of `n H` in `H`.
* `Singularity.zpow_mul_zpow_pow_eq_self`: if `g ≠ 0` and `a * a' + p * b' = 1`, then `(g ^ a) ^ a' * (g ^ b') ^ p = g`.
* `Singularity.mem_of_zpow_mem_of_pow_mem`: if a subfield `K` contains `x ^ p` for each `x` and `g ^ a ∈ K` with `a * a' + p * b' = 1`, then `g ∈ K`.

## The proof

For the first fact, write `f` for multiplication by `n`. Then `f H ≤ f G ≤ H`. The map `f` is injective, so the index of `f H` in `f G` is the index of `H` in `G` (`AddSubgroup.relIndex_map_map_of_injective`). The index is multiplicative in towers (`AddSubgroup.relIndex_mul_relIndex` and `AddSubgroup.relIndex_mul_index`). So the index of `f H` in `H` is the product of the index of `H` in `G` and the index of `f G` in `H`, and this is the index of `f G` in `G`.

For the second fact, `(g ^ a) ^ a' * (g ^ b') ^ p = g ^ (a * a' + p * b') = g ^ 1 = g` (`zpow_mul` and `zpow_add₀`). The first factor is in `K` since `K` is closed under integer powers, and the second factor is a `p`-th power.

## The choices

The index of `n H` in `H` is written as `AddSubgroup.relIndex`, with `n H` as the image of `H` under `nsmulAddMonoidHom n`. The index is a natural number and it is `0` when it is infinite, so the statement holds also for infinite index. No finiteness hypothesis is needed. The condition that `a` is prime to `p` is given by integers `a'` and `b'` with `a * a' + p * b' = 1`.

## What is not proved

* The step by a `p`-th root of the handbook is not proved here. This file gives only the two algebraic facts that it uses.

## References

* Volume 9, Section 6.11 of the singularity handbook.
* Mathlib, `Mathlib.GroupTheory.Index` (the index and the relative index of subgroups).
-/

namespace Singularity

/-- **The index of `n Γ` in a subgroup that contains `n Γ`.** Let multiplication by `n` be injective on `G`, and let `H` be a subgroup of `G` with `n • g ∈ H` for each `g`. Then the index of `n G` in `G` is equal to the index of `n H` in `H`. -/
theorem index_range_nsmul_eq_relIndex_map {G : Type*} [AddCommGroup G] {n : ℕ}
    (hn : Function.Injective (nsmulAddMonoidHom n : G →+ G)) {H : AddSubgroup G}
    (hH : ∀ g : G, n • g ∈ H) :
    (nsmulAddMonoidHom n : G →+ G).range.index =
      (H.map (nsmulAddMonoidHom n : G →+ G)).relIndex H := by
  have h1 : H.map (nsmulAddMonoidHom n : G →+ G) ≤ (nsmulAddMonoidHom n : G →+ G).range :=
    AddSubgroup.map_le_range (nsmulAddMonoidHom n : G →+ G) H
  have h2 : (nsmulAddMonoidHom n : G →+ G).range ≤ H := by
    intro x hx
    obtain ⟨g, rfl⟩ := AddMonoidHom.mem_range.mp hx
    exact hH g
  have h3 : (H.map (nsmulAddMonoidHom n : G →+ G)).relIndex
      (nsmulAddMonoidHom n : G →+ G).range = H.index := by
    rw [AddMonoidHom.range_eq_map, AddSubgroup.relIndex_map_map_of_injective H ⊤ hn,
      AddSubgroup.relIndex_top_right]
  rw [← AddSubgroup.relIndex_mul_relIndex _ _ H h1 h2, h3,
    ← AddSubgroup.relIndex_mul_index h2]
  exact mul_comm _ _

/-- **A power prime to `p` and a `p`-th power give back the element.** Let `g ≠ 0` in a field and let `a * a' + p * b' = 1`. Then `(g ^ a) ^ a' * (g ^ b') ^ p = g`. -/
theorem zpow_mul_zpow_pow_eq_self {F : Type*} [Field F] {g : F} (hg : g ≠ 0) {a a' b' : ℤ}
    {p : ℕ} (h : a * a' + (p : ℤ) * b' = 1) : (g ^ a) ^ a' * (g ^ b') ^ (p : ℤ) = g := by
  rw [← zpow_mul, ← zpow_mul, ← zpow_add₀ hg, mul_comm b' (p : ℤ), h, zpow_one]

/-- **A subfield that contains the `p`-th powers and a power prime to `p`.** Let `K` be a subfield of `F` that contains `x ^ p` for each `x`. If `g ^ a ∈ K` and `a * a' + p * b' = 1`, then `g ∈ K`. So `F^p(g^a) = F^p(g)` when `p` does not divide `a`. -/
theorem mem_of_zpow_mem_of_pow_mem {F : Type*} [Field F] (K : Subfield F) {p : ℕ}
    (hK : ∀ x : F, x ^ p ∈ K) {g : F} {a a' b' : ℤ} (h : a * a' + (p : ℤ) * b' = 1)
    (hga : g ^ a ∈ K) : g ∈ K := by
  rcases eq_or_ne g 0 with rfl | hg
  · exact K.zero_mem
  · have hp : (g ^ b') ^ (p : ℤ) ∈ K := by
      rw [zpow_natCast]
      exact hK _
    have hmem : (g ^ a) ^ a' * (g ^ b') ^ (p : ℤ) ∈ K := K.mul_mem (K.zpow_mem hga a') hp
    rwa [zpow_mul_zpow_pow_eq_self hg h] at hmem

end Singularity
