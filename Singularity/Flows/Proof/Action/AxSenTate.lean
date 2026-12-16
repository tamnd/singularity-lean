/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.AxSenTate
import Singularity.Flows.Proof.Large.Embedding

/-!
# The Ax-Sen-Tate bound in the large field

The proof of Statement F works in the large field `P = κ((t^ℝ))` of `Singularity/Flows/Proof/Large/Embedding.lean`, with `κ` a field of Definition 20.2.1 of characteristic `p`. This file gives the bound of Ax, Sen and Tate there in the forms the proof uses. In characteristic `p` the constant is `1`: the bound does not depend on the degree of the element, nor on the element.

## Main results

* `Singularity.Charts.distance_le_of_forall_aeval_eq_zero`: if `E` is closed under `p`-th roots in `P` and every root of the minimal polynomial of `x` over `E` is within `r` of `x`, then `dist(x, E) ≤ r`.
* `Singularity.Charts.distance_le_of_forall_isConjRoot`: the same with the conjugates of `x` over a smaller field `M ⊆ E`.
* `Singularity.Charts.distance_perfectClosure_le_of_forall_isConjRoot`: **Ax's bound** in characteristic `p`. If every conjugate of `x` over `M` is within `r` of `x`, then `dist(x, M^perf) ≤ r`.
* `Singularity.Charts.IsModelField.forall_distance_perfectClosure_le`: Theorem 5.3.7 for a family `T` of elements. If every isometric automorphism of `P` that fixes a subfield `M` of countable transcendence degree moves each element of `T` by at most `r`, then each element of `T` is within `r` of `M^perf`.
* `Singularity.Charts.IsModelField.distance_perfectClosure_eq_sSup`: `dist(τ, M^perf)` is the supremum of `|g(τ) - τ|` over these automorphisms.

## The proof

Suppose that `dist(x, E) > r`. Then the minimal polynomial of `x` over `E` is monic of positive degree, and all its roots lie in the open disc of radius `dist(x, E)` about `x`. So it is an open disc witness (Definition 15.3.1). Over a field closed under `p`-th roots there is none, by the Frobenius barycentre (`Singularity.Charts.not_isOpenDiscWitness_of_pow_mem`).

For `M ⊆ E` the minimal polynomial of `x` over `E` divides the minimal polynomial of `x` over `M` (read over `E` with `Singularity.Monomialization.aeval_map_inclusion`), so its roots are conjugates of `x` over `M`. The perfect closure `M^perf` of `M` in `P` is closed under `p`-th roots and contains `M`.

The family form and the supremum are Theorem 5.3.7 (`Singularity.Charts.distance_perfectClosure_le` and `isLUB_distance_perfectClosure`) for the fields `κ` of Definition 20.2.1.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Cardinal Polynomial

universe u

namespace Singularity.Charts

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

section Conjugates

variable [IsAlgClosed (HahnSeries ℝ κ)] (p : ℕ) [Fact p.Prime] [CharP k p]

/-- **The Ax-Sen-Tate bound over a field closed under `p`-th roots.** Let `E` be a subfield of `Ω` closed under `p`-th roots in `Ω`, and `x` integral over `E`. If every root of the minimal polynomial of `x` over `E` is within `r` of `x`, then `dist(x, E) ≤ r`. Otherwise the minimal polynomial is an open disc witness over `E`, and there is none (`not_isOpenDiscWitness_of_pow_mem`). -/
theorem distance_le_of_forall_aeval_eq_zero {E : IntermediateField k (HahnSeries ℝ κ)}
    (hE : ∀ y : HahnSeries ℝ κ, y ^ p ∈ E → y ∈ E) {x : HahnSeries ℝ κ} (hx : IsIntegral E x)
    {r : ℝ≥0} (h : ∀ y : HahnSeries ℝ κ, aeval y (minpoly E x) = 0 → absVal (y - x) ≤ r) :
    distance E x ≤ r := by
  have hp : p.Prime := Fact.out
  have : ExpChar k p := ExpChar.prime hp
  refine not_lt.1 fun hlt => not_isOpenDiscWitness_of_pow_mem p hp hE (U := x)
    (g := minpoly E x) ⟨zero_le.trans_lt hlt, minpoly.monic hx, minpoly.natDegree_pos hx,
      fun y hy => ?_⟩
  rw [mem_roots_map_of_injective (algebraMap E (HahnSeries ℝ κ)).injective (minpoly.ne_zero hx),
    ← aeval_def] at hy
  rw [Valuation.map_sub_swap]
  exact (h y hy).trans_lt hlt

/-- **The Ax-Sen-Tate bound with conjugates over a smaller field.** Let `M ⊆ E` be subfields of `Ω`, with `E` closed under `p`-th roots in `Ω`, and `x` integral over `M`. If every conjugate of `x` over `M` is within `r` of `x`, then `dist(x, E) ≤ r`. -/
theorem distance_le_of_forall_isConjRoot {M E : IntermediateField k (HahnSeries ℝ κ)}
    (hME : M ≤ E) (hE : ∀ y : HahnSeries ℝ κ, y ^ p ∈ E → y ∈ E) {x : HahnSeries ℝ κ}
    (hx : IsIntegral M x) {r : ℝ≥0}
    (h : ∀ y : HahnSeries ℝ κ, IsConjRoot M x y → absVal (y - x) ≤ r) : distance E x ≤ r := by
  set i : M →+* E := (IntermediateField.inclusion hME : M →+* E)
  have hfE : aeval x ((minpoly M x).map i) = 0 := by
    rw [aeval_map_inclusion]
    exact minpoly.aeval M x
  have hxE : IsIntegral E x := ⟨(minpoly M x).map i, (minpoly.monic hx).map i, by
    rw [← aeval_def]
    exact hfE⟩
  refine distance_le_of_forall_aeval_eq_zero p hE hxE fun y hy =>
    h y (isConjRoot_of_aeval_eq_zero hx ?_)
  obtain ⟨q, hq⟩ := minpoly.dvd E x hfE
  rw [← aeval_map_inclusion hME, hq, map_mul, hy, zero_mul]

omit [IsAlgClosed (HahnSeries ℝ κ)] in
/-- The perfect closure `M^perf` of a subfield `M` in `Ω` contains `M` and is closed under `p`-th roots in `Ω`. -/
theorem mem_perfectClosure_of_pow_mem (M : IntermediateField k (HahnSeries ℝ κ))
    (y : HahnSeries ℝ κ) :
    y ^ p ∈ (perfectClosure M (HahnSeries ℝ κ)).restrictScalars k →
      y ∈ (perfectClosure M (HahnSeries ℝ κ)).restrictScalars k := by
  have : ExpChar k p := ExpChar.prime Fact.out
  have : ExpChar M p := expChar_of_injective_algebraMap (algebraMap k M).injective p
  intro hy
  rw [IntermediateField.mem_restrictScalars, mem_perfectClosure_iff_pow_mem p] at hy ⊢
  obtain ⟨n, hn⟩ := hy
  exact ⟨n + 1, by rwa [pow_succ', pow_mul]⟩

include p in
/-- **Ax's bound in characteristic `p`.** Let `M` be a subfield of `Ω` and `x` integral over `M`. If every conjugate of `x` over `M` is within `r` of `x`, then `x` is within `r` of the perfect closure: `dist(x, M^perf) ≤ r`. The constant is `1`, whatever the degree of `x`. -/
theorem distance_perfectClosure_le_of_forall_isConjRoot {M : IntermediateField k (HahnSeries ℝ κ)}
    {x : HahnSeries ℝ κ} (hx : IsIntegral M x) {r : ℝ≥0}
    (h : ∀ y : HahnSeries ℝ κ, IsConjRoot M x y → absVal (y - x) ≤ r) :
    distance ((perfectClosure M (HahnSeries ℝ κ)).restrictScalars k) x ≤ r :=
  distance_le_of_forall_isConjRoot p
    (fun m hm => (IntermediateField.mem_restrictScalars k).2
      ((perfectClosure M (HahnSeries ℝ κ)).algebraMap_mem ⟨m, hm⟩))
    (mem_perfectClosure_of_pow_mem p M) hx h

end Conjugates

section Model

variable (p : ℕ) [Fact p.Prime] [CharP k p] {M : IntermediateField k (HahnSeries ℝ κ)}
  (hM : Algebra.trdeg k M ≤ ℵ₀)

include p hM

/-- **Theorem 5.3.7 for a family of elements** (Ax, Sen and Tate in characteristic `p`). Let `κ` be a field of Definition 20.2.1 and `M` a subfield of `Ω = κ((t^ℝ))` with `trdeg_k M ≤ ℵ₀`. If every isometric automorphism of `Ω` that fixes `M` pointwise moves each element of `T` by at most `r`, then each element of `T` is within `r` of the perfect closure `M^perf`. -/
theorem IsModelField.forall_distance_perfectClosure_le (hκ : IsModelField k κ)
    {T : Set (HahnSeries ℝ κ)} {r : ℝ≥0}
    (h : ∀ g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ, IsIsometric g → (∀ m ∈ M, g m = m) →
      ∀ τ ∈ T, absVal (g τ - τ) ≤ r) :
    ∀ τ ∈ T, distance ((perfectClosure M (HahnSeries ℝ κ)).restrictScalars k) τ ≤ r := by
  have := hκ.isAlgClosed
  have : CharP κ p := charP_of_injective_algebraMap (algebraMap k κ).injective p
  intro τ hτ
  exact distance_perfectClosure_le hκ.aleph0_lt_trdeg hκ.card_lt_trdeg hM p
    fun g hg hgM => h g hg hgM τ hτ

/-- **Theorem 5.3.7, the supremum.** For a field `κ` of Definition 20.2.1 and a subfield `M` of `Ω` with `trdeg_k M ≤ ℵ₀`, `dist(τ, M^perf)` is the supremum of `|g(τ) - τ|` over the isometric automorphisms `g` of `Ω` that fix `M` pointwise. -/
theorem IsModelField.distance_perfectClosure_eq_sSup (hκ : IsModelField k κ)
    (τ : HahnSeries ℝ κ) :
    distance ((perfectClosure M (HahnSeries ℝ κ)).restrictScalars k) τ =
      sSup {s | ∃ g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ, IsIsometric g ∧ (∀ m ∈ M, g m = m) ∧
        s = absVal (g τ - τ)} := by
  have := hκ.isAlgClosed
  have : CharP κ p := charP_of_injective_algebraMap (algebraMap k κ).injective p
  refine ((isLUB_distance_perfectClosure hκ.aleph0_lt_trdeg hκ.card_lt_trdeg hM
    (τ := τ) p).csSup_eq ⟨_, RingEquiv.refl _, fun _ => rfl, fun _ _ => rfl, rfl⟩).symm

end Model

end Singularity.Charts
