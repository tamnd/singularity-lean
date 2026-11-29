/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Data.Int.GCD
import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Groups with denominators prime to `p`

Let `M` be an additive commutative group and let `L ≤ A` be two additive subgroups of `M`. Let `p` be a natural number. The hypothesis (H) is: for each `a ∈ A` there is a natural number `N` prime to `p` with `N • a ∈ L`. The model is a lattice `L = ℤ^m` in a group `A` with `ℤ^m ⊆ A ⊆ ℤ_(p)^m`, for example a value group with denominators prime to `p`. This file proves that `A` and `L` have the same reduction modulo `p^n`: `A = L + p^n A` and `L ∩ p^n A = p^n L`, so the natural map `L / p^n L → A / p^n A` is bijective.

## Main definitions

* `Singularity.PrimeToPDenominators`: the hypothesis (H).
* `Singularity.quotientPowNsmulMap`: the natural map `L / p^n L → A / p^n A` for `L ≤ A`.

## Main results

* `Singularity.eq_gcdA_zsmul_add_gcdB_zsmul`: the lemma of Bezout, `x = s • (N • x) + t • (m • x)` for coprime `N` and `m`.
* `Singularity.mem_of_nsmul_mem_of_coprime`: if `N` and `m` are coprime and `N • x` and `m • x` are in a subgroup `H`, then `x ∈ H`.
* `Singularity.PrimeToPDenominators.exists_eq_add_pow_nsmul`: under (H), each `a ∈ A` is `b + p^n • c` with `b ∈ L` and `c ∈ A`.
* `Singularity.PrimeToPDenominators.eq_sup_map_pow_nsmul`: under (H), `A = L ⊔ p^n A`.
* `Singularity.PrimeToPDenominators.mem_of_pow_nsmul_mem` and `Singularity.PrimeToPDenominators.mem_of_nsmul_mem`: under (H), if `a ∈ A` and `p^n • a ∈ L`, then `a ∈ L`.
* `Singularity.PrimeToPDenominators.inf_map_pow_nsmul` and `Singularity.PrimeToPDenominators.inf_map_nsmul`: under (H), `L ⊓ p^n A = p^n L`.
* `Singularity.PrimeToPDenominators.bijective_quotientPowNsmulMap`: under (H), the map `L / p^n L → A / p^n A` is bijective.

## The proof

All statements come from the lemma of Bezout. If `N` is prime to `p`, then `N` is prime to `q = p^n`, so there are integers `s` and `t` with `s N + t q = 1`. Then `x = s • (N • x) + t • (q • x)` for each `x ∈ M`. For `a ∈ A` with `N • a ∈ L`, this gives `a = b + q • c` with `b = s • (N • a) ∈ L` and `c = t • a ∈ A`. If also `q • a ∈ L`, then both terms are in `L`, so `a ∈ L`. The map of quotients is surjective by the first statement and injective by the second one. The proofs do not use that `p` is prime or that `M` is torsion free.

## What is not proved

* The module has no statement on valued fields. It does not prove that the value group of a valuation satisfies (H).
* The module has no statement on the index of `p^n L` in `L`.

## References

* Volume 5, Chapter 4 of the singularity handbook, the tame value groups.
-/

namespace Singularity

variable {M : Type*} [AddCommGroup M]

/-- The lemma of Bezout in an additive group: if `N` and `m` are coprime, then `x = s • (N • x) + t • (m • x)` with the integers `s = Nat.gcdA N m` and `t = Nat.gcdB N m`. -/
theorem eq_gcdA_zsmul_add_gcdB_zsmul {N m : ℕ} (h : N.Coprime m) (x : M) :
    x = N.gcdA m • (N • x) + N.gcdB m • (m • x) := by
  have hb : (N : ℤ) * N.gcdA m + m * N.gcdB m = 1 := by
    have := Nat.gcd_eq_gcd_ab N m
    rw [h] at this
    exact_mod_cast this.symm
  rw [← natCast_zsmul, ← natCast_zsmul, ← mul_zsmul, ← mul_zsmul, ← add_zsmul,
    mul_comm (N.gcdA m), mul_comm (N.gcdB m), hb, one_zsmul]

/-- If `N` and `m` are coprime and `N • x` and `m • x` are in a subgroup `H`, then `x ∈ H`. -/
theorem mem_of_nsmul_mem_of_coprime (H : AddSubgroup M) {N m : ℕ} (h : N.Coprime m) {x : M}
    (hN : N • x ∈ H) (hm : m • x ∈ H) : x ∈ H := by
  rw [eq_gcdA_zsmul_add_gcdB_zsmul h x]
  exact H.add_mem (H.zsmul_mem hN _) (H.zsmul_mem hm _)

/-- The hypothesis (H) on two subgroups `L` and `A` of `M`: for each `a ∈ A` there is a natural number `N` prime to `p` with `N • a ∈ L`. -/
def PrimeToPDenominators (p : ℕ) (L A : AddSubgroup M) : Prop :=
  ∀ a ∈ A, ∃ N : ℕ, N.Coprime p ∧ N • a ∈ L

namespace PrimeToPDenominators

variable {p : ℕ} {L A : AddSubgroup M}

/-- Under (H), each `a ∈ A` is `b + p^n • c` with `b ∈ L` and `c ∈ A`. -/
theorem exists_eq_add_pow_nsmul (hH : PrimeToPDenominators p L A) (n : ℕ) {a : M}
    (ha : a ∈ A) : ∃ b ∈ L, ∃ c ∈ A, a = b + p ^ n • c := by
  obtain ⟨N, hNp, hN⟩ := hH a ha
  refine ⟨N.gcdA (p ^ n) • (N • a), L.zsmul_mem hN _, N.gcdB (p ^ n) • a,
    A.zsmul_mem ha _, ?_⟩
  conv_lhs => rw [eq_gcdA_zsmul_add_gcdB_zsmul (hNp.pow_right n) a]
  rw [← natCast_zsmul _ (p ^ n), ← natCast_zsmul _ (p ^ n), ← mul_zsmul, ← mul_zsmul,
    mul_comm (N.gcdB (p ^ n))]

/-- Under (H) and `L ≤ A`, the group `A` is `L ⊔ p^n A`, where `p^n A` is the image of `A` under the multiplication by `p^n`. -/
theorem eq_sup_map_pow_nsmul (hLA : L ≤ A) (hH : PrimeToPDenominators p L A) (n : ℕ) :
    A = L ⊔ A.map (nsmulAddMonoidHom (p ^ n)) := by
  refine le_antisymm (fun a ha => ?_) (sup_le hLA ?_)
  · obtain ⟨b, hb, c, hc, rfl⟩ := hH.exists_eq_add_pow_nsmul n ha
    exact AddSubgroup.add_mem_sup hb ⟨c, hc, rfl⟩
  · rintro _ ⟨c, hc, rfl⟩
    exact A.nsmul_mem hc _

/-- Under (H), if `a ∈ A` and `p^n • a ∈ L`, then `a ∈ L`. -/
theorem mem_of_pow_nsmul_mem (hH : PrimeToPDenominators p L A) (n : ℕ) {a : M} (ha : a ∈ A)
    (hpa : p ^ n • a ∈ L) : a ∈ L := by
  obtain ⟨N, hNp, hN⟩ := hH a ha
  exact mem_of_nsmul_mem_of_coprime L (hNp.pow_right n) hN hpa

/-- Under (H), if `a ∈ A` and `p • a ∈ L`, then `a ∈ L`. -/
theorem mem_of_nsmul_mem (hH : PrimeToPDenominators p L A) {a : M} (ha : a ∈ A)
    (hpa : p • a ∈ L) : a ∈ L :=
  hH.mem_of_pow_nsmul_mem 1 ha (by rwa [pow_one])

/-- Under (H) and `L ≤ A`, the elements of `L` of the form `p^n • a` with `a ∈ A` are the elements `p^n • b` with `b ∈ L`: `L ∩ p^n A = p^n L`. -/
theorem inf_map_pow_nsmul (hLA : L ≤ A) (hH : PrimeToPDenominators p L A) (n : ℕ) :
    L ⊓ A.map (nsmulAddMonoidHom (p ^ n)) = L.map (nsmulAddMonoidHom (p ^ n)) := by
  refine le_antisymm ?_ (le_inf ?_ (AddSubgroup.map_mono hLA))
  · rintro _ ⟨hx, a, ha, rfl⟩
    exact ⟨a, hH.mem_of_pow_nsmul_mem n ha hx, rfl⟩
  · rintro _ ⟨b, hb, rfl⟩
    exact L.nsmul_mem hb _

/-- Under (H) and `L ≤ A`, `L ∩ p A = p L`. -/
theorem inf_map_nsmul (hLA : L ≤ A) (hH : PrimeToPDenominators p L A) :
    L ⊓ A.map (nsmulAddMonoidHom p) = L.map (nsmulAddMonoidHom p) := by
  simpa using hH.inf_map_pow_nsmul hLA 1

end PrimeToPDenominators

/-- The natural map `L / p^n L → A / p^n A` for `L ≤ A`. Here `p^n L` is the range of the multiplication by `p^n` on `L`. -/
def quotientPowNsmulMap (p n : ℕ) {L A : AddSubgroup M} (hLA : L ≤ A) :
    L ⧸ (nsmulAddMonoidHom (α := L) (p ^ n)).range →+
      A ⧸ (nsmulAddMonoidHom (α := A) (p ^ n)).range :=
  QuotientAddGroup.map _ _ (AddSubgroup.inclusion hLA) (by
    rintro _ ⟨b, rfl⟩
    exact ⟨AddSubgroup.inclusion hLA b, (map_nsmul _ _ _).symm⟩)

/-- The value of `quotientPowNsmulMap` on a class. -/
@[simp]
theorem quotientPowNsmulMap_mk (p n : ℕ) {L A : AddSubgroup M} (hLA : L ≤ A) (b : L) :
    quotientPowNsmulMap p n hLA (b : L ⧸ (nsmulAddMonoidHom (α := L) (p ^ n)).range) =
      ((AddSubgroup.inclusion hLA b : A) : A ⧸ (nsmulAddMonoidHom (α := A) (p ^ n)).range) :=
  rfl

namespace PrimeToPDenominators

variable {p : ℕ} {L A : AddSubgroup M}

/-- Under (H), the map `L / p^n L → A / p^n A` is surjective. -/
theorem surjective_quotientPowNsmulMap (hLA : L ≤ A) (hH : PrimeToPDenominators p L A)
    (n : ℕ) : Function.Surjective (quotientPowNsmulMap p n hLA) := by
  intro y
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨b, hb, c, hc, e⟩ := hH.exists_eq_add_pow_nsmul n a.2
  refine ⟨((⟨b, hb⟩ : L) : L ⧸ (nsmulAddMonoidHom (α := L) (p ^ n)).range), ?_⟩
  rw [quotientPowNsmulMap_mk, QuotientAddGroup.eq]
  refine ⟨⟨c, hc⟩, Subtype.ext ?_⟩
  simp [e]

/-- Under (H), the map `L / p^n L → A / p^n A` is injective. -/
theorem injective_quotientPowNsmulMap (hLA : L ≤ A) (hH : PrimeToPDenominators p L A)
    (n : ℕ) : Function.Injective (quotientPowNsmulMap p n hLA) := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective y
  rw [quotientPowNsmulMap_mk, QuotientAddGroup.eq_zero_iff] at hy
  obtain ⟨c, hc⟩ := hy
  have h1 : p ^ n • (c : M) = b := by simpa using congrArg Subtype.val hc
  have hcL : (c : M) ∈ L := hH.mem_of_pow_nsmul_mem n c.2 (h1 ▸ b.2)
  rw [QuotientAddGroup.eq_zero_iff]
  exact ⟨⟨c, hcL⟩, Subtype.ext (by simp [h1])⟩

/-- Under (H), the map `L / p^n L → A / p^n A` is bijective. -/
theorem bijective_quotientPowNsmulMap (hLA : L ≤ A) (hH : PrimeToPDenominators p L A)
    (n : ℕ) : Function.Bijective (quotientPowNsmulMap p n hLA) :=
  ⟨hH.injective_quotientPowNsmulMap hLA n, hH.surjective_quotientPowNsmulMap hLA n⟩

end PrimeToPDenominators

end Singularity
