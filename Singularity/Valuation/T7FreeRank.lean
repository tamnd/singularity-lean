/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T7LineField
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.LinearAlgebra.Finsupp.Pi
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.LinearCombination

/-!
# The free rank of a value group (Target T7)

This module is part of the work on Target T7 (issue #685), Level 7, box B7, case D. It formalizes the algebraic core of Section 11.51 of Volume 9 of the handbook, "The form F(z) under steps and a field without this form". The free rank `h(Γ)` of an abelian group `Γ` is the rank of `Hom(Γ, ℤ)` (`freeRank`), and `ρ(Γ)` is the dimension of `Γ/pΓ` over `𝔽_p` (`pRank`). In Lean `Γ/pΓ` is the tensor product `𝔽_p ⊗ Γ`. A torsion-free group of finite rational rank is a group with `Module.IsTorsionFree ℤ Γ` and `Module.rank ℤ Γ < ℵ₀`. The value groups and the valuations are not in Lean, so the results on value groups are stated for abelian groups and their subgroups.

## Main results

* `freeRank` and `pRank` (Definition 11.51.1).
* `free_finite_dual`, `freeRank_le_finrank`, `le_freeRank_of_equiv` and `exists_split` (Lemma 11.51.2, part 1): for `Γ` torsion-free of finite rational rank `n`, `Hom(Γ, ℤ)` is free of rank `h(Γ) ≤ n`, `Γ = A ⊕ ℤ^h(Γ)` with `h(A) = 0`, and `s ≤ h(Γ)` when `Γ ≅ A ⊕ ℤ^s`.
* `one_tmul_eq_zero_iff`, `linearIndependent_of_one_tmul`, `finite_and_pRank_le`, `pRank_le_finrank` and `freeRank_le_pRank` (Lemma 11.51.2, part 2): `Γ/pΓ` is finite and `h(Γ) ≤ ρ(Γ) ≤ n`.
* `freeRank_prod`, `freeRank_prod_pi` and `pRank_prod_pi` (Lemma 11.51.2, part 3): `h(A ⊕ B) = h(A) + h(B)`, `h(A ⊕ ℤ^s) = h(A) + s` and `ρ(A ⊕ ℤ^s) = ρ(A) + s`.
* `freeRank_eq_zero_of_divisible`, `pRank_eq_zero_of_divisible`, `pRank_eq_zero_iff`, `freeRank_eq_one_iff` and `freeRank_le_one_and_pRank_le_one` (Lemma 11.51.2, part 4): divisible groups have `h = ρ = 0`, `ρ(Γ) = 0` if and only if `Γ = pΓ`, and for rational rank `1`, `h(Γ) ≤ 1`, `ρ(Γ) ≤ 1` and `h(Γ) = 1` if and only if `Γ` is cyclic.
* `freeRank_eq_of_injective` and `freeRank_eq_of_le` (Lemma 11.51.2, part 5): if `Γ ≤ Γ'` and `nΓ' ⊆ Γ` with `n ≠ 0`, then `h(Γ) = h(Γ')` and the rational ranks are equal.
* `equiv_sup`, `freeRank_sup`, `pRank_prod_lt_iff` and `freeRank_prod_of_divisible` (Lemma 11.51.3, in group form): if no nonzero integer combination of `δ_1, …, δ_r` lies in `A`, then `A + ∑ ℤδ_j ≅ A ⊕ ℤ^r`, `h` and `ρ` grow by `r`, and for `A` of rational rank `1`, `ρ(A ⊕ ℤ^r) < r + 1` if and only if `A = pA`.
* `le_freeRank_sup`, `freeRank_tower` and `not_eq_sup_of_freeRank_lt` (Theorem 11.51.4, in group form): `h(A + ∑ ℤδ_j) ≥ r`, `h` is constant along a chain `Γ_0 ≤ Γ_1 ≤ ⋯` with `p Γ_(i+1) ⊆ Γ_i`, and no member of such a chain has the form `A + ∑_{j ≤ r} ℤδ_j` when `h(Γ_0) < r`.
* `ZInv`, `freeRank_zInv`, `pRank_zInv`, `freeRank_pi_zInv`, `freeRank_example_three` and `freeRank_example_four` (Theorem 11.51.5, parts 2 to 4, in group form): `h(ℤ[1/p]^m) = ρ(ℤ[1/p]^m) = 0`, `h(ℤ[1/p] ⊕ ℤ[1/ℓ] ⊕ ℤ) = 1` and `ρ = 2` for `p ∤ ℓ`, and `h = ρ = 1` for `ℤ[1/p]^2 ⊕ ℤ`.
* `not_pow_of_derivation` (Theorem 11.51.6, part 1, the first claim): if a derivation `D` kills `A` and `B` and `A D y ≠ 0`, then `A y + B` is not a `p`-th power.
* `exists_mul_eq_one_add` and `pow_eq_of_mul_eq_one_add` (Corollary 11.51.7, part 1): the exponent `s` with `s d = 1 + p n` and the identity `(y ^ d H) ^ s = y H ^ s (y ^ n) ^ p`.
* `nilpotent_tensor` (Proposition 11.51.8, part 2): the element `ξ = θ ⊗ 1 - ∑ b_i ⊗ c_i` of `E' ⊗_F K` is nonzero with `ξ ^ p = 0`.
* `minor_eq_zero` and `derivation_sum_pow` (Corollary 11.51.9, the linear algebra and the formula for `da`).
* `derivation_UW`, `minor_UW`, `add_ne_zero_of_algebraicIndependent`, `div_pow_eq_of_pow` and `freeRank_example_delta` (Example 11.51.10, parts 1, 2, 3, 5 and 6): `d(UW) ∧ dV = (W + U V ^ p) dU ∧ dV`, `W + U V ^ p ≠ 0`, the identities for `θ / x_3` and `g`, and `h(Δ) = ρ(Δ) = 2` for `Δ = ℤ[1/p] ⊕ ℤ^2`.
* `exercise_three`, `exercise_three_ker`, `exercise_three_surj`, `exercise_three_cases`, `exercise_four`, `exercise_six`, `divisible_pi` and `eq_of_divisible` (Exercises 3, 4, 6 and 7). Exercise 2 is in Lean as `freeRank_le_one_and_pRank_le_one`.

No hypothesis is a claim of the handbook. The equality `Γ_{E_1} = Δ` of Example 11.51.10 is the claim of Corollary 6.10.17, and it is not used.

## What is not proved

* Kuhlmann's theorem (Theorem 11.51.5, part 1, and the field `E_∞` without the form `F(z)`) is not in Lean.
* The valuations are not in Lean. So the value formula of Lemma 11.51.3, part 1, the statements on wild fields and case D, the good rings, and the field statements of Theorems 11.51.4 and 11.51.5 are in Lean only in their group form.
* Lemma 11.51.2, part 5, is in Lean for groups. The equality `ρ(E(a^{1/p})) = ρ(E)` for fields uses Lemma 11.8.1, part 4, and it is not in Lean.
* Theorem 11.51.6, parts 2 and 3, Corollary 11.51.7, part 2, Proposition 11.51.8, parts 1, 3 and 4, and the `p`-basis statements of Corollary 11.51.9 are field statements on `p`-bases, algebraic closures and degrees. Only their algebraic core above is in Lean.
* Exercise 2 is in Lean as the bounds `h(Γ) ≤ 1` and `ρ(Γ) ≤ 1`. Exercise 5 is not in Lean.

## References

* The handbook, Volume 9, Section 11.51 (Definition 11.51.1, Lemmas 11.51.2 and 11.51.3, Theorems 11.51.4 to 11.51.6, Corollaries 11.51.7 and 11.51.9, Proposition 11.51.8, Example 11.51.10, Exercises 2 to 4, 6 and 7).
* F.-V. Kuhlmann, Value groups, residue fields and bad places of rational function fields, Trans. Amer. Math. Soc. 356 (2004), Theorem 1.6. This theorem is not in Lean.
-/

open Module Cardinal TensorProduct

universe u v

namespace Singularity

namespace T7FreeRank

section Defs

variable (Γ : Type*) [AddCommGroup Γ]

/-- **Definition 11.51.1, the free rank** (Volume 9 of the handbook). The free rank `h(Γ)` of an abelian group `Γ` is the rank of the group `Hom(Γ, ℤ)`. Lemma 11.51.2, part 1 (`free_finite_dual`), shows that `Hom(Γ, ℤ)` is free of finite rank when `Γ` is torsion-free of finite rational rank. -/
noncomputable def freeRank : ℕ :=
  finrank ℤ (Dual ℤ Γ)

/-- **Definition 11.51.1, the number `ρ(Γ)`** (Volume 9 of the handbook). This is `dim_{𝔽_p} Γ/pΓ`. In Lean the quotient `Γ/pΓ` is the tensor product `𝔽_p ⊗ Γ` (`one_tmul_eq_zero_iff`). -/
noncomputable def pRank (p : ℕ) : ℕ :=
  finrank (ZMod p) (ZMod p ⊗[ℤ] Γ)

/-- The group `Γ` is `n`-divisible: `Γ = nΓ`. -/
def IsDivisibleBy (n : ℕ) : Prop :=
  ∀ x : Γ, ∃ y : Γ, (n : ℤ) • y = x

end Defs

section Dual

variable {Γ : Type*} [AddCommGroup Γ] [Module.IsTorsionFree ℤ Γ]

theorem smul_eq_zero_of_ne {n : ℤ} (hn : n ≠ 0) {x : Γ} (h : n • x = 0) : x = 0 :=
  (smul_eq_zero_iff_right hn).mp h

omit [Module.IsTorsionFree ℤ Γ] in
/-- A homomorphism to `ℤ` that is zero on a set `s` of `Γ` is zero on each element of `Γ` that has a nonzero multiple in the span of `s`. -/
theorem dual_eq_zero_of_smul_mem {s : Set Γ} {φ : Dual ℤ Γ} (hφ : ∀ x ∈ s, φ x = 0) {x : Γ}
    {a : ℤ} (ha : a ≠ 0) (hx : a • x ∈ Submodule.span ℤ s) : φ x = 0 := by
  have h1 : Submodule.span ℤ s ≤ LinearMap.ker φ := Submodule.span_le.mpr hφ
  have h2 := h1 hx
  rw [LinearMap.mem_ker, map_smul, smul_eq_mul] at h2
  exact (mul_eq_zero.mp h2).resolve_left ha

omit [Module.IsTorsionFree ℤ Γ] in
/-- **Lemma 11.51.2, part 1, the restriction** (Volume 9 of the handbook). Let `Γ` be torsion-free of finite rational rank. For a maximal linearly independent family `s` of `Γ`, the restriction `Hom(Γ, ℤ) → ℤ^s` is injective, and `s` has at most `rank Γ` elements. -/
theorem exists_dual_injective (hΓ : Module.rank ℤ Γ < ℵ₀) :
    ∃ (s : Finset Γ) (f : Dual ℤ Γ →ₗ[ℤ] (s → ℤ)), Function.Injective f ∧
      s.card ≤ finrank ℤ Γ := by
  obtain ⟨s, hs, hmax⟩ := exists_maximal_linearIndepOn ℤ (id : Γ → Γ)
  have hli : LinearIndependent ℤ (fun x : s => (x : Γ)) := hs
  have hcard : #s ≤ Module.rank ℤ Γ := hli.cardinal_le_rank
  have hfin : s.Finite := Cardinal.lt_aleph0_iff_set_finite.mp (hcard.trans_lt hΓ)
  set t := hfin.toFinset
  have hts : (t : Set Γ) = s := hfin.coe_toFinset
  refine ⟨t, LinearMap.pi fun i : t => Dual.eval ℤ Γ (i : Γ), ?_, ?_⟩
  · refine (injective_iff_map_eq_zero _).mpr fun φ hφ => LinearMap.ext fun x => ?_
    have h0 : ∀ y ∈ s, φ y = 0 := fun y hy => by
      have := congrFun hφ ⟨y, by rw [← Finset.mem_coe, hts]; exact hy⟩
      simpa using this
    by_cases hx : x ∈ s
    · simpa using h0 x hx
    · obtain ⟨a, ha, hax⟩ := hmax x hx
      rw [Set.image_id] at hax
      simpa using dual_eq_zero_of_smul_mem h0 ha hax
  · have h1 : (#s : Cardinal) = (t.card : Cardinal) := by
      rw [← hts]
      exact Cardinal.mk_coe_finset
    have h2 : Module.rank ℤ Γ = (finrank ℤ Γ : Cardinal) :=
      (Cardinal.cast_toNat_of_lt_aleph0 hΓ).symm
    rw [h1, h2] at hcard
    exact_mod_cast hcard

omit [Module.IsTorsionFree ℤ Γ] in
/-- **Lemma 11.51.2, part 1** (Volume 9 of the handbook). Let `Γ` be torsion-free of finite rational rank `n`. Then `Hom(Γ, ℤ)` is free of finite rank `h(Γ) ≤ n`. -/
theorem free_finite_dual (hΓ : Module.rank ℤ Γ < ℵ₀) :
    Module.Free ℤ (Dual ℤ Γ) ∧ Module.Finite ℤ (Dual ℤ Γ) ∧ freeRank Γ ≤ finrank ℤ Γ := by
  obtain ⟨s, f, hf, hs⟩ := exists_dual_injective hΓ
  have hfin : Module.Finite ℤ (Dual ℤ Γ) := Module.Finite.of_injective f hf
  have htf : Module.IsTorsionFree ℤ (Dual ℤ Γ) := hf.moduleIsTorsionFree f (map_smul f)
  refine ⟨inferInstance, hfin, ?_⟩
  calc freeRank Γ ≤ finrank ℤ (s → ℤ) := LinearMap.finrank_le_finrank_of_injective hf
    _ = s.card := by simp
    _ ≤ finrank ℤ Γ := hs

omit [Module.IsTorsionFree ℤ Γ] in
theorem free_dual (hΓ : Module.rank ℤ Γ < ℵ₀) : Module.Free ℤ (Dual ℤ Γ) :=
  (free_finite_dual hΓ).1

omit [Module.IsTorsionFree ℤ Γ] in
theorem finite_dual (hΓ : Module.rank ℤ Γ < ℵ₀) : Module.Finite ℤ (Dual ℤ Γ) :=
  (free_finite_dual hΓ).2.1

omit [Module.IsTorsionFree ℤ Γ] in
theorem freeRank_le_finrank (hΓ : Module.rank ℤ Γ < ℵ₀) : freeRank Γ ≤ finrank ℤ Γ :=
  (free_finite_dual hΓ).2.2

end Dual

section Sum

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- The free rank is a property of the group: isomorphic groups have the same free rank. -/
theorem freeRank_congr (e : A ≃ₗ[ℤ] B) : freeRank A = freeRank B :=
  (e.dualMap.finrank_eq).symm

/-- `h(ℤ^s) = s`. -/
@[simp]
theorem freeRank_pi (s : ℕ) : freeRank (Fin s → ℤ) = s := by
  rw [freeRank, Module.finrank_eq_card_basis (Pi.basisFun ℤ (Fin s)).dualBasis, Fintype.card_fin]

/-- The free rank is additive over a direct sum, when both duals are free of finite rank. -/
theorem freeRank_prod_of_dual [Module.Free ℤ (Dual ℤ A)] [Module.Finite ℤ (Dual ℤ A)]
    [Module.Free ℤ (Dual ℤ B)] [Module.Finite ℤ (Dual ℤ B)] :
    freeRank (A × B) = freeRank A + freeRank B := by
  rw [freeRank, ← (Module.dualProdDualEquivDual ℤ A B).finrank_eq, Module.finrank_prod]
  rfl

/-- **Lemma 11.51.2, part 3, for `h`** (Volume 9 of the handbook). For torsion-free groups `A` and `B` of finite rational rank, `h(A ⊕ B) = h(A) + h(B)`. -/
theorem freeRank_prod [Module.IsTorsionFree ℤ A] [Module.IsTorsionFree ℤ B]
    (hA : Module.rank ℤ A < ℵ₀) (hB : Module.rank ℤ B < ℵ₀) :
    freeRank (A × B) = freeRank A + freeRank B := by
  have := free_dual hA
  have := finite_dual hA
  have := free_dual hB
  have := finite_dual hB
  exact freeRank_prod_of_dual

/-- **Lemma 11.51.2, part 3, for `h`** (Volume 9 of the handbook). `h(A ⊕ ℤ^s) = h(A) + s` for each torsion-free group `A` of finite rational rank. -/
theorem freeRank_prod_pi [Module.IsTorsionFree ℤ A] (hA : Module.rank ℤ A < ℵ₀) (s : ℕ) :
    freeRank (A × (Fin s → ℤ)) = freeRank A + s := by
  rw [freeRank_prod hA (by simp), freeRank_pi]

theorem rank_prod_lt {A : Type u} {B : Type v} [AddCommGroup A] [AddCommGroup B]
    (hA : Module.rank ℤ A < ℵ₀) (hB : Module.rank ℤ B < ℵ₀) :
    Module.rank ℤ (A × B) < ℵ₀ := by
  let e : B ≃ₗ[ℤ] LinearMap.ker (LinearMap.fst ℤ A B) :=
    (LinearEquiv.ofInjective _ LinearMap.inr_injective).trans
      (LinearEquiv.ofEq _ _ (LinearMap.ker_fst ℤ A B).symm)
  have h1 := LinearMap.lift_rank_eq_of_surjective (f := LinearMap.fst ℤ A B)
    LinearMap.fst_surjective
  have h3 : Module.rank ℤ (LinearMap.ker (LinearMap.fst ℤ A B)) < ℵ₀ := by
    have h := e.lift_rank_eq
    have h' : Cardinal.lift.{max u v} (Module.rank ℤ B) < ℵ₀ := Cardinal.lift_lt_aleph0.mpr hB
    rw [h] at h'
    exact Cardinal.lift_lt_aleph0.mp h'
  have h4 : Cardinal.lift.{u} (Module.rank ℤ (A × B)) < ℵ₀ := by
    rw [h1]
    exact Cardinal.add_lt_aleph0 (Cardinal.lift_lt_aleph0.mpr hA) (Cardinal.lift_lt_aleph0.mpr h3)
  exact Cardinal.lift_lt_aleph0.mp h4

/-- A group with an injective map to a torsion-free group of finite rational rank is torsion-free of finite rational rank. -/
theorem of_injective [Module.IsTorsionFree ℤ B] (hB : Module.rank ℤ B < ℵ₀) (f : A →ₗ[ℤ] B)
    (hf : Function.Injective f) : Module.IsTorsionFree ℤ A ∧ Module.rank ℤ A < ℵ₀ :=
  ⟨hf.moduleIsTorsionFree f (map_smul f), Cardinal.lift_lt_aleph0.mp
    ((LinearMap.lift_rank_le_of_injective f hf).trans_lt (Cardinal.lift_lt_aleph0.mpr hB))⟩

end Sum

section Split

variable {Γ : Type u} [AddCommGroup Γ] [Module.IsTorsionFree ℤ Γ]

/-- **Lemma 11.51.2, part 1, the largest free summand** (Volume 9 of the handbook). If `Γ ≅ A ⊕ ℤ^s`, then `s ≤ h(Γ)`. -/
theorem le_freeRank_of_equiv (hΓ : Module.rank ℤ Γ < ℵ₀) {A : Type*} [AddCommGroup A] {s : ℕ}
    (e : Γ ≃ₗ[ℤ] A × (Fin s → ℤ)) : s ≤ freeRank Γ := by
  obtain ⟨_, hA⟩ := of_injective hΓ (e.symm.toLinearMap ∘ₗ LinearMap.inl ℤ A (Fin s → ℤ))
    (e.symm.injective.comp LinearMap.inl_injective)
  rw [freeRank_congr e, freeRank_prod_pi hA]
  omega

/-- The dual of a free group of finite rank has the same rank. -/
theorem finrank_dual_of_free {M : Type*} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M] :
    finrank ℤ (Dual ℤ M) = finrank ℤ M := by
  rw [Module.finrank_eq_card_basis (Module.finBasis ℤ M).dualBasis, Fintype.card_fin]

/-- **Lemma 11.51.2, part 1, the splitting** (Volume 9 of the handbook). Let `Γ` be torsion-free of finite rational rank. Then `Γ = A ⊕ B` with `B ≅ ℤ^h(Γ)` and `h(A) = 0`. In Lean `A` is a subgroup of `Γ`. -/
theorem exists_split (hΓ : Module.rank ℤ Γ < ℵ₀) :
    ∃ A : Submodule ℤ Γ, freeRank A = 0 ∧ Nonempty (Γ ≃ₗ[ℤ] A × (Fin (freeRank Γ) → ℤ)) := by
  have := free_dual hΓ
  have := finite_dual hΓ
  set h := freeRank Γ with hh
  let b : Basis (Fin h) ℤ (Dual ℤ Γ) := Module.finBasis ℤ (Dual ℤ Γ)
  let Φ : Γ →ₗ[ℤ] (Fin h → ℤ) := LinearMap.pi fun i => b i
  let I := LinearMap.range Φ
  have hsurj : Function.Surjective Φ.rangeRestrict.dualMap := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← b.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine ⟨LinearMap.proj i ∘ₗ I.subtype, ?_⟩
    ext x
    rfl
  have hI : finrank ℤ I = h := by
    refine le_antisymm ?_ ?_
    · calc finrank ℤ I ≤ finrank ℤ (Fin h → ℤ) := Submodule.finrank_le I
        _ = h := by simp
    · calc h = finrank ℤ (Dual ℤ Γ) := rfl
        _ = finrank ℤ (LinearMap.range Φ.rangeRestrict.dualMap) := by
          rw [LinearMap.range_eq_top.mpr hsurj, finrank_top]
        _ ≤ finrank ℤ (Dual ℤ I) := LinearMap.finrank_range_le _
        _ = finrank ℤ I := finrank_dual_of_free
  let e : I ≃ₗ[ℤ] (Fin h → ℤ) := (Module.finBasisOfFinrankEq ℤ I hI).equivFun
  let Ψ : Γ →ₗ[ℤ] (Fin h → ℤ) := e.toLinearMap ∘ₗ Φ.rangeRestrict
  have hΨ : Function.Surjective Ψ := e.surjective.comp Φ.surjective_rangeRestrict
  let σ := LinearMap.splittingOfFunOnFintypeSurjective Ψ hΨ
  have hσ : ∀ v, Ψ (σ v) = v := fun v =>
    LinearMap.congr_fun (LinearMap.splittingOfFunOnFintypeSurjective_splits Ψ hΨ) v
  let A := LinearMap.ker Ψ
  let π : Γ →ₗ[ℤ] Γ := LinearMap.id - σ ∘ₗ Ψ
  have hπ : ∀ x, π x = x - σ (Ψ x) := fun x => rfl
  have hmem : ∀ x, π x ∈ A := fun x => by
    rw [hπ, LinearMap.mem_ker, map_sub, hσ, sub_self]
  let F : Γ →ₗ[ℤ] A × (Fin h → ℤ) := (LinearMap.codRestrict A π hmem).prod Ψ
  let G : A × (Fin h → ℤ) →ₗ[ℤ] Γ := A.subtype.coprod σ
  have hGF : G ∘ₗ F = LinearMap.id := by
    refine LinearMap.ext fun x => ?_
    change (π x : Γ) + σ (Ψ x) = x
    rw [hπ, sub_add_cancel]
  have hFG : F ∘ₗ G = LinearMap.id := by
    refine LinearMap.ext fun av => ?_
    obtain ⟨a, v⟩ := av
    have ha : Ψ a = 0 := a.2
    have hG : G (a, v) = (a : Γ) + σ v := rfl
    have hΨG : Ψ (G (a, v)) = v := by rw [hG, map_add, ha, hσ, zero_add]
    refine Prod.ext (Subtype.ext ?_) hΨG
    change π (G (a, v)) = a
    rw [hπ, hΨG, hG, add_sub_cancel_right]
  let E : Γ ≃ₗ[ℤ] A × (Fin h → ℤ) := LinearEquiv.ofLinearMap F G hFG hGF
  refine ⟨A, ?_, ⟨E⟩⟩
  have hA : Module.rank ℤ A < ℵ₀ := (Submodule.rank_le A).trans_lt hΓ
  have h2 := freeRank_congr E
  rw [freeRank_prod_pi hA, ← hh] at h2
  omega

end Split

section PRank

variable {p : ℕ}

variable {Γ : Type u} [AddCommGroup Γ]

theorem intCast_smul_tmul (n : ℤ) (x : Γ) :
    (n : ZMod p) • ((1 : ZMod p) ⊗ₜ[ℤ] x) = (1 : ZMod p) ⊗ₜ[ℤ] (n • x) := by
  rw [smul_tmul', smul_eq_mul, mul_one, ← smul_tmul, zsmul_eq_mul, mul_one]

theorem span_one_tmul :
    Submodule.span (ZMod p) (Set.range fun x : Γ => (1 : ZMod p) ⊗ₜ[ℤ] x) = ⊤ := by
  refine Submodule.eq_top_iff'.mpr fun t => ?_
  induction t using TensorProduct.inductionOn with
  | tmul z x =>
    have : z ⊗ₜ[ℤ] x = z • ((1 : ZMod p) ⊗ₜ[ℤ] x) := by rw [smul_tmul', smul_eq_mul, mul_one]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
  | add a b ha hb => exact add_mem ha hb

/-- `1 ⊗ x = 0` in `𝔽_p ⊗ Γ` if and only if `x ∈ pΓ`. So `𝔽_p ⊗ Γ` is `Γ/pΓ`. -/
theorem one_tmul_eq_zero_iff (x : Γ) :
    (1 : ZMod p) ⊗ₜ[ℤ] x = 0 ↔ ∃ y : Γ, (p : ℤ) • y = x := by
  constructor
  · intro h
    let f : ZMod p →ₗ[ℤ] ℤ ⧸ Ideal.span {(p : ℤ)} :=
      (Int.quotientSpanNatEquivZMod p).symm.toAddEquiv.toIntLinearEquiv.toLinearMap
    let ψ := (quotTensorEquivQuotSMul Γ (Ideal.span {(p : ℤ)})).toLinearMap ∘ₗ f.rTensor Γ
    have hf : f 1 = 1 := map_one (Int.quotientSpanNatEquivZMod p).symm
    have h1 : ψ ((1 : ZMod p) ⊗ₜ[ℤ] x) = Submodule.Quotient.mk x := by
      simp only [ψ, LinearMap.coe_comp, Function.comp_apply, LinearMap.rTensor_tmul, hf,
        LinearEquiv.coe_coe, quotTensorEquivQuotSMul_mk_one_tmul]
    rw [h, map_zero, eq_comm, Submodule.Quotient.mk_eq_zero, Submodule.ideal_span_singleton_smul,
      Submodule.mem_smul_pointwise_iff_exists] at h1
    obtain ⟨y, -, hy⟩ := h1
    exact ⟨y, hy⟩
  · rintro ⟨y, rfl⟩
    rw [← smul_tmul, zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, zero_tmul]

variable [Fact p.Prime]

/-- **Lemma 11.51.2, part 2, the key step** (Volume 9 of the handbook). If the classes of `δ_i` in `Γ/pΓ` are linearly independent over `𝔽_p`, then the `δ_i` are linearly independent over `ℤ`. -/
theorem linearIndependent_of_one_tmul [Module.IsTorsionFree ℤ Γ] {ι : Type*} {δ : ι → Γ}
    (h : LinearIndependent (ZMod p) fun i => (1 : ZMod p) ⊗ₜ[ℤ] δ i) : LinearIndependent ℤ δ := by
  rw [linearIndependent_iff'] at h ⊢
  intro s
  suffices H : ∀ n : ℕ, ∀ g : ι → ℤ, ∑ i ∈ s, (g i).natAbs ≤ n → ∑ i ∈ s, g i • δ i = 0 →
      ∀ i ∈ s, g i = 0 from fun g hg => H _ g le_rfl hg
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro g hn hg
  have hdvd : ∀ i ∈ s, (p : ℤ) ∣ g i := by
    have h0 := h s (fun i => (g i : ZMod p)) (by
      simp_rw [intCast_smul_tmul]
      rw [← TensorProduct.tmul_sum, hg, TensorProduct.tmul_zero])
    intro i hi
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (h0 i hi)
  set g' : ι → ℤ := fun i => g i / p
  have hgg : ∀ i ∈ s, g i = p * g' i := fun i hi => (Int.mul_ediv_cancel' (hdvd i hi)).symm
  have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hg' : ∑ i ∈ s, g' i • δ i = 0 := by
    apply (smul_eq_zero_iff_right hp0).mp
    rw [Finset.smul_sum, ← hg]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [smul_smul, ← hgg i hi]
  by_cases hz : ∀ i ∈ s, g i = 0
  · exact hz
  push Not at hz
  obtain ⟨j, hj, hgj⟩ := hz
  have habs : ∀ i ∈ s, (g i).natAbs = p * (g' i).natAbs := fun i hi => by
    rw [hgg i hi, Int.natAbs_mul, Int.natAbs_natCast]
  have hlt : ∑ i ∈ s, (g' i).natAbs < n := by
    refine lt_of_lt_of_le (Finset.sum_lt_sum (fun i hi => ?_) ⟨j, hj, ?_⟩) hn
    · rw [habs i hi]
      exact Nat.le_mul_of_pos_left _ (Fact.out : p.Prime).pos
    · rw [habs j hj]
      have hne : (g' j).natAbs ≠ 0 := by
        intro h0
        apply hgj
        rw [hgg j hj, Int.natAbs_eq_zero.mp h0, mul_zero]
      exact lt_mul_left (Nat.pos_of_ne_zero hne) (Fact.out : p.Prime).one_lt
  have h0 := ih _ hlt g' le_rfl hg'
  intro i hi
  rw [hgg i hi, h0 i hi, mul_zero]

/-- **Lemma 11.51.2, part 2, `ρ ≤ n`** (Volume 9 of the handbook). Let `Γ` be torsion-free of finite rational rank `n`. Then `Γ/pΓ` is finite and `ρ(Γ) ≤ n`. -/
theorem finite_and_pRank_le [Module.IsTorsionFree ℤ Γ] (hΓ : Module.rank ℤ Γ < ℵ₀) :
    Module.Finite (ZMod p) (ZMod p ⊗[ℤ] Γ) ∧ pRank Γ p ≤ finrank ℤ Γ := by
  obtain ⟨b, hbS, hspan, hli⟩ :=
    exists_linearIndependent (ZMod p) (Set.range fun x : Γ => (1 : ZMod p) ⊗ₜ[ℤ] x)
  have hlift : ∀ y : b, ∃ x : Γ, (1 : ZMod p) ⊗ₜ[ℤ] x = y := fun y => hbS y.2
  choose δ hδ using hlift
  have hli' : LinearIndependent (ZMod p) fun y : b => (1 : ZMod p) ⊗ₜ[ℤ] δ y := by
    have : (fun y : b => (1 : ZMod p) ⊗ₜ[ℤ] δ y) = Subtype.val := funext hδ
    rw [this]
    exact hli
  have hZ := linearIndependent_of_one_tmul hli'
  have hcard := hZ.cardinal_lift_le_rank
  have hfin : b.Finite := by
    have h1 : Cardinal.lift.{u} #b < ℵ₀ :=
      hcard.trans_lt (Cardinal.lift_lt_aleph0.mpr hΓ)
    exact Cardinal.lt_aleph0_iff_set_finite.mp (Cardinal.lift_lt_aleph0.mp h1)
  have hspan' : Submodule.span (ZMod p) (Set.range ((↑) : b → ZMod p ⊗[ℤ] Γ)) = ⊤ := by
    rw [Subtype.range_coe, hspan, span_one_tmul]
  let B := Basis.mk hli hspan'.ge
  have := hfin.fintype
  have hF : Module.Finite (ZMod p) (ZMod p ⊗[ℤ] Γ) := Module.Finite.of_basis B
  refine ⟨hF, ?_⟩
  have h1 : pRank Γ p = Fintype.card b := Module.finrank_eq_card_basis B
  have h2 : Module.rank ℤ Γ = (finrank ℤ Γ : Cardinal) :=
    (Cardinal.cast_toNat_of_lt_aleph0 hΓ).symm
  rw [h2, Cardinal.mk_fintype, Cardinal.lift_natCast, Cardinal.lift_natCast] at hcard
  rw [h1]
  exact_mod_cast hcard

theorem finite_tensor [Module.IsTorsionFree ℤ Γ] (hΓ : Module.rank ℤ Γ < ℵ₀) :
    Module.Finite (ZMod p) (ZMod p ⊗[ℤ] Γ) :=
  (finite_and_pRank_le hΓ).1

theorem pRank_le_finrank [Module.IsTorsionFree ℤ Γ] (hΓ : Module.rank ℤ Γ < ℵ₀) :
    pRank Γ p ≤ finrank ℤ Γ :=
  (finite_and_pRank_le hΓ).2

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

omit [Fact p.Prime] in
/-- The number `ρ` is a property of the group. -/
theorem pRank_congr (e : A ≃ₗ[ℤ] B) : pRank A p = pRank B p :=
  (AlgebraTensorModule.congr (LinearEquiv.refl (ZMod p) (ZMod p)) e).finrank_eq

/-- `ρ(ℤ^s) = s`. -/
@[simp]
theorem pRank_pi (s : ℕ) : pRank (Fin s → ℤ) p = s := by
  rw [pRank, (TensorProduct.piScalarRight ℤ (ZMod p) (ZMod p) (Fin s)).finrank_eq,
    Module.finrank_fin_fun]

/-- `ρ` is additive over a direct sum, when both quotients are finite. -/
theorem pRank_prod_of_finite [Module.Finite (ZMod p) (ZMod p ⊗[ℤ] A)]
    [Module.Finite (ZMod p) (ZMod p ⊗[ℤ] B)] : pRank (A × B) p = pRank A p + pRank B p := by
  rw [pRank, (TensorProduct.prodRight ℤ (ZMod p) (ZMod p) A B).finrank_eq, Module.finrank_prod]
  rfl

/-- **Lemma 11.51.2, part 3, for `ρ`** (Volume 9 of the handbook). `ρ(A ⊕ ℤ^s) = ρ(A) + s` for each torsion-free group `A` of finite rational rank. -/
theorem pRank_prod_pi [Module.IsTorsionFree ℤ A] (hA : Module.rank ℤ A < ℵ₀) (s : ℕ) :
    pRank (A × (Fin s → ℤ)) p = pRank A p + s := by
  have := finite_tensor (p := p) hA
  have : Module.Finite (ZMod p) (ZMod p ⊗[ℤ] (Fin s → ℤ)) :=
    Module.Finite.equiv (TensorProduct.piScalarRight ℤ (ZMod p) (ZMod p) (Fin s)).symm
  rw [pRank_prod_of_finite, pRank_pi]

/-- **Lemma 11.51.2, part 2, `h ≤ ρ`** (Volume 9 of the handbook). Let `Γ` be torsion-free of finite rational rank `n`. Then `h(Γ) ≤ ρ(Γ) ≤ n`. -/
theorem freeRank_le_pRank [Module.IsTorsionFree ℤ Γ] (hΓ : Module.rank ℤ Γ < ℵ₀) :
    freeRank Γ ≤ pRank Γ p ∧ pRank Γ p ≤ finrank ℤ Γ := by
  refine ⟨?_, pRank_le_finrank hΓ⟩
  obtain ⟨A, -, ⟨e⟩⟩ := exists_split hΓ
  have hA : Module.rank ℤ A < ℵ₀ := (Submodule.rank_le A).trans_lt hΓ
  rw [pRank_congr e, pRank_prod_pi hA]
  omega

end PRank

section Divisible

variable {Γ : Type*} [AddCommGroup Γ]

theorem pow_dvd_of_divisible {n : ℕ} (hΓ : IsDivisibleBy Γ n) (φ : Dual ℤ Γ) (k : ℕ) (x : Γ) :
    (n : ℤ) ^ k ∣ φ x := by
  induction k generalizing x with
  | zero => exact one_dvd _
  | succ k ih =>
    obtain ⟨y, rfl⟩ := hΓ x
    rw [map_smul, smul_eq_mul, pow_succ']
    exact mul_dvd_mul_left _ (ih y)

/-- A homomorphism `Γ → ℤ` on an `n`-divisible group, `n ≥ 2`, is zero, because each value is divisible by each power of `n`. -/
theorem dual_eq_zero_of_divisible {n : ℕ} (hn : 2 ≤ n) (hΓ : IsDivisibleBy Γ n) (φ : Dual ℤ Γ) :
    φ = 0 := by
  refine LinearMap.ext fun x => ?_
  refine Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (pow_dvd_of_divisible hΓ φ (φ x).natAbs x) ?_
  rw [Int.natAbs_pow, Int.natAbs_natCast]
  exact Nat.lt_pow_self (by omega)

theorem subsingleton_dual_of_divisible {n : ℕ} (hn : 2 ≤ n) (hΓ : IsDivisibleBy Γ n) :
    Subsingleton (Dual ℤ Γ) :=
  ⟨fun φ ψ => by rw [dual_eq_zero_of_divisible hn hΓ φ, dual_eq_zero_of_divisible hn hΓ ψ]⟩

/-- **Lemma 11.51.2, part 4, for `h`** (Volume 9 of the handbook). If `Γ = nΓ` with `n ≥ 2`, then `h(Γ) = 0`. -/
theorem freeRank_eq_zero_of_divisible {n : ℕ} (hn : 2 ≤ n) (hΓ : IsDivisibleBy Γ n) :
    freeRank Γ = 0 := by
  have := subsingleton_dual_of_divisible hn hΓ
  exact Module.finrank_zero_of_subsingleton

theorem subsingleton_tensor_of_divisible {p : ℕ} (hΓ : IsDivisibleBy Γ p) :
    Subsingleton (ZMod p ⊗[ℤ] Γ) := by
  refine subsingleton_of_forall_eq 0 fun t => ?_
  induction t using TensorProduct.inductionOn with
  | tmul z x =>
    obtain ⟨y, rfl⟩ := hΓ x
    rw [← smul_tmul, zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, zero_tmul]
  | add a b ha hb => rw [ha, hb, add_zero]

/-- **Lemma 11.51.2, part 4, for `ρ`** (Volume 9 of the handbook). If `Γ = pΓ`, then `ρ(Γ) = 0`. -/
theorem pRank_eq_zero_of_divisible {p : ℕ} [Fact p.Prime] (hΓ : IsDivisibleBy Γ p) : pRank Γ p = 0 := by
  have := subsingleton_tensor_of_divisible hΓ
  exact Module.finrank_zero_of_subsingleton

/-- If `Γ/pΓ` is finite, then `ρ(Γ) = 0` if and only if `Γ = pΓ`. -/
theorem pRank_eq_zero_iff {p : ℕ} [Fact p.Prime] [Module.Finite (ZMod p) (ZMod p ⊗[ℤ] Γ)] :
    pRank Γ p = 0 ↔ IsDivisibleBy Γ p := by
  refine ⟨fun h x => ?_, pRank_eq_zero_of_divisible⟩
  have := Module.finrank_zero_iff.mp h
  exact (one_tmul_eq_zero_iff x).mp (Subsingleton.elim _ _)

theorem divisible_pi {ι : Type*} {G : ι → Type*} [∀ i, AddCommGroup (G i)] {n : ℕ}
    (h : ∀ i, IsDivisibleBy (G i) n) : IsDivisibleBy (∀ i, G i) n := fun x =>
  ⟨fun i => (h i (x i)).choose, funext fun i => (h i (x i)).choose_spec⟩

/-- **Exercise 7 of Section 11.51** (Volume 9 of the handbook). Let `A ≤ B` be subgroups of a torsion-free group with `pB ⊆ A`. If `A` is `p`-divisible, then `A = B`. -/
theorem eq_of_divisible {G : Type*} [AddCommGroup G] [Module.IsTorsionFree ℤ G]
    {A B : Submodule ℤ G} {p : ℕ} (hp : p ≠ 0) (hAB : A ≤ B) (hpB : ∀ x ∈ B, (p : ℤ) • x ∈ A)
    (hA : IsDivisibleBy A p) : A = B := by
  refine le_antisymm hAB fun x hx => ?_
  obtain ⟨y, hy⟩ := hA ⟨_, hpB x hx⟩
  have h1 : (p : ℤ) • (y : G) = (p : ℤ) • x := congrArg Subtype.val hy
  have h2 : (p : ℤ) • ((y : G) - x) = 0 := by rw [smul_sub, h1, sub_self]
  have h3 := smul_eq_zero_of_ne (Nat.cast_ne_zero.mpr hp) h2
  rw [← sub_eq_zero.mp h3]
  exact y.2

end Divisible

section RankOne

variable {Γ : Type u} [AddCommGroup Γ] [Module.IsTorsionFree ℤ Γ]

/-- **Lemma 11.51.2, part 4, the case `n = 1`** (Volume 9 of the handbook). Let `Γ` be torsion-free of rational rank `1`. Then `h(Γ) = 1` if and only if `Γ` is cyclic. -/
theorem freeRank_eq_one_iff (hΓ : Module.rank ℤ Γ = 1) : freeRank Γ = 1 ↔ IsAddCyclic Γ := by
  have hfin : Module.rank ℤ Γ < ℵ₀ := by rw [hΓ]; exact Cardinal.one_lt_aleph0
  constructor
  · intro h
    have := free_dual hfin
    have := finite_dual hfin
    have hpos : 0 < finrank ℤ (Dual ℤ Γ) := by
      change 0 < freeRank Γ
      omega
    obtain ⟨φ, hφ⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
    obtain ⟨y, hy⟩ : ∃ y, φ y ≠ 0 := by
      by_contra! H
      exact hφ (LinearMap.ext H)
    have hinj : Function.Injective φ := by
      refine (injective_iff_map_eq_zero φ).mpr fun x hx => ?_
      by_contra hx0
      have hli : ¬ LinearIndependent ℤ ![x, y] := by
        intro hli
        have h2 := hli.cardinal_lift_le_rank
        rw [hΓ, Cardinal.mk_fin, Cardinal.lift_natCast, Cardinal.lift_one] at h2
        exact absurd h2 (by norm_num)
      rw [LinearIndependent.pair_iff] at hli
      push Not at hli
      obtain ⟨a, b, hab, hne⟩ := hli
      have h1 := congrArg φ hab
      rw [map_add, map_smul, map_smul, hx, smul_zero, zero_add, map_zero, smul_eq_mul] at h1
      have hb : b = 0 := (mul_eq_zero.mp h1).resolve_right hy
      rw [hb, zero_smul, add_zero] at hab
      have ha : a = 0 := by
        by_contra ha
        exact hx0 (smul_eq_zero_of_ne ha hab)
      exact hne ha hb
    exact isAddCyclic_of_injective φ.toAddMonoidHom hinj
  · intro h
    obtain ⟨g, hg⟩ := IsAddCyclic.exists_generator (α := Γ)
    have hg0 : g ≠ 0 := by
      rintro rfl
      have : Subsingleton Γ := ⟨fun a b => by
        obtain ⟨m, hm⟩ := hg a
        obtain ⟨n, hn⟩ := hg b
        simp only [smul_zero] at hm hn
        rw [← hm, ← hn]⟩
      rw [rank_subsingleton'] at hΓ
      exact zero_ne_one hΓ
    let f : ℤ →ₗ[ℤ] Γ := LinearMap.toSpanSingleton ℤ Γ g
    have hf : Function.Bijective f := by
      refine ⟨(injective_iff_map_eq_zero f).mpr fun n hn => ?_, fun x => ?_⟩
      · by_contra h0
        exact hg0 (smul_eq_zero_of_ne h0 hn)
      · obtain ⟨n, hn⟩ := hg x
        exact ⟨n, hn⟩
    let e : (Fin 1 → ℤ) ≃ₗ[ℤ] Γ :=
      (LinearEquiv.funUnique (Fin 1) ℤ ℤ).trans (LinearEquiv.ofBijective f hf)
    rw [← freeRank_congr e, freeRank_pi]

/-- **Lemma 11.51.2, part 4, the bound for `n = 1`** (Volume 9 of the handbook). Let `Γ` be torsion-free of rational rank `1`. Then `h(Γ) ≤ 1` and `ρ(Γ) ≤ 1`. -/
theorem freeRank_le_one_and_pRank_le_one (hΓ : Module.rank ℤ Γ = 1) (p : ℕ) [Fact p.Prime] :
    freeRank Γ ≤ 1 ∧ pRank Γ p ≤ 1 := by
  have hfin : Module.rank ℤ Γ < ℵ₀ := by rw [hΓ]; exact Cardinal.one_lt_aleph0
  have h1 : finrank ℤ Γ = 1 := Module.finrank_eq_of_rank_eq hΓ
  have h2 := freeRank_le_pRank (p := p) hfin
  omega

end RankOne

section Invariance

variable {A : Type u} {B : Type v} [AddCommGroup A] [AddCommGroup B]

/-- **Lemma 11.51.2, part 5, in a general form** (Volume 9 of the handbook). Let `f : A → B` be injective, and let `g : B → A` satisfy `f (g x) = n x` with `n ≠ 0`. If `B` is torsion-free of finite rational rank, then `h(A) = h(B)` and `A` and `B` have the same rational rank. -/
theorem freeRank_eq_of_injective [Module.IsTorsionFree ℤ B] (hB : Module.rank ℤ B < ℵ₀)
    (f : A →ₗ[ℤ] B) (hf : Function.Injective f) (g : B →ₗ[ℤ] A) {n : ℤ} (hn : n ≠ 0)
    (hfg : ∀ x, f (g x) = n • x) :
    freeRank A = freeRank B ∧ Cardinal.lift.{v} (Module.rank ℤ A) = Cardinal.lift.{u} (Module.rank ℤ B) := by
  obtain ⟨_, hA⟩ := of_injective hB f hf
  have hgf : ∀ y, g (f y) = n • y := fun y => hf (by rw [hfg, map_smul])
  have hg : Function.Injective g := by
    refine (injective_iff_map_eq_zero g).mpr fun x hx => ?_
    have := hfg x
    rw [hx, map_zero, eq_comm] at this
    exact smul_eq_zero_of_ne hn this
  have := free_dual hA
  have := finite_dual hA
  have := free_dual hB
  have := finite_dual hB
  have h1 : Function.Injective f.dualMap := by
    refine (injective_iff_map_eq_zero _).mpr fun ψ hψ => LinearMap.ext fun x => ?_
    have h := LinearMap.congr_fun hψ (g x)
    rw [LinearMap.dualMap_apply, hfg, map_smul, LinearMap.zero_apply, smul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left hn
  have h2 : Function.Injective g.dualMap := by
    refine (injective_iff_map_eq_zero _).mpr fun φ hφ => LinearMap.ext fun y => ?_
    have h := LinearMap.congr_fun hφ (f y)
    rw [LinearMap.dualMap_apply, hgf, map_smul, LinearMap.zero_apply, smul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left hn
  refine ⟨le_antisymm (LinearMap.finrank_le_finrank_of_injective h2)
    (LinearMap.finrank_le_finrank_of_injective h1), le_antisymm ?_ ?_⟩
  · exact LinearMap.lift_rank_le_of_injective f hf
  · exact LinearMap.lift_rank_le_of_injective g hg

/-- **Lemma 11.51.2, part 5** (Volume 9 of the handbook). Let `Γ ≤ Γ'` be subgroups of a torsion-free group with `nΓ' ⊆ Γ`, `n ≠ 0`, and let `Γ'` have finite rational rank. Then `h(Γ) = h(Γ')`, and `Γ` and `Γ'` have the same rational rank. For a step `E' = E(a^{1/p})` the handbook takes `n = p`, `Γ = Γ_E` and `Γ' = Γ_E'`. -/
theorem freeRank_eq_of_le {G : Type u} [AddCommGroup G] [Module.IsTorsionFree ℤ G]
    {Γ Γ' : Submodule ℤ G} (hle : Γ ≤ Γ') {n : ℤ} (hn : n ≠ 0) (hsmul : ∀ x ∈ Γ', n • x ∈ Γ)
    (hΓ' : Module.rank ℤ Γ' < ℵ₀) :
    freeRank Γ = freeRank Γ' ∧ Module.rank ℤ Γ = Module.rank ℤ Γ' := by
  let g : Γ' →ₗ[ℤ] Γ :=
    LinearMap.codRestrict Γ (n • Γ'.subtype) fun x => hsmul x x.2
  have h := freeRank_eq_of_injective hΓ' (Submodule.inclusion hle) (Submodule.inclusion_injective hle) g hn
    fun x => rfl
  exact ⟨h.1, by simpa using h.2⟩

/-- **Theorem 11.51.4, part 2, in group form** (Volume 9 of the handbook). Let `Γ 0 ≤ Γ 1 ≤ ⋯` be subgroups of a torsion-free group with `p Γ (i+1) ⊆ Γ i`, as for the value groups of a tower of steps. If `Γ k` has finite rational rank, then `h(Γ i) = h(Γ 0)` for `i ≤ k`. -/
theorem freeRank_tower {G : Type u} [AddCommGroup G] [Module.IsTorsionFree ℤ G]
    (Γ : ℕ → Submodule ℤ G) (hle : ∀ i, Γ i ≤ Γ (i + 1)) {n : ℤ} (hn : n ≠ 0)
    (hsmul : ∀ i, ∀ x ∈ Γ (i + 1), n • x ∈ Γ i) {k : ℕ} (hk : Module.rank ℤ (Γ k) < ℵ₀) :
    ∀ i ≤ k, freeRank (Γ i) = freeRank (Γ 0) := by
  have hmono : Monotone Γ := monotone_nat_of_le_succ hle
  intro i hi
  induction i with
  | zero => rfl
  | succ i ih =>
    have hr : Module.rank ℤ (Γ (i + 1)) < ℵ₀ :=
      (Submodule.rank_mono (hmono hi)).trans_lt hk
    rw [← ih (by omega), (freeRank_eq_of_le (hle i) hn (hsmul i) hr).1]

end Invariance

section Sup

variable {G : Type u} [AddCommGroup G]

/-- **Lemma 11.51.3, part 1, the direct sum** (Volume 9 of the handbook). Let `A` be a subgroup of `G` and let `δ_1, …, δ_r ∈ G` be such that no nonzero integer combination of the `δ_j` lies in `A`. Then `A + ∑ ℤδ_j ≅ A ⊕ ℤ^r`. In the handbook `A = Γ_F` and `δ_j = ν(z_j)`, and the condition holds because the `ν(z_j)` are linearly independent modulo `ℚΓ_F`. -/
theorem equiv_sup (A : Submodule ℤ G) {r : ℕ} (δ : Fin r → G)
    (hδ : ∀ e : Fin r → ℤ, ∑ j, e j • δ j ∈ A → e = 0) :
    Nonempty ((A ⊔ Submodule.span ℤ (Set.range δ) : Submodule ℤ G) ≃ₗ[ℤ] A × (Fin r → ℤ)) := by
  let L : A × (Fin r → ℤ) →ₗ[ℤ] G := A.subtype.coprod (Fintype.linearCombination ℤ δ)
  have hL : ∀ a e, L (a, e) = (a : G) + ∑ j, e j • δ j := fun a e => by
    simp [L, Fintype.linearCombination_apply]
  have hinj : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).mpr fun ⟨a, e⟩ h0 => ?_
    rw [hL] at h0
    have hmem : ∑ j, e j • δ j ∈ A := by
      rw [eq_neg_of_add_eq_zero_right h0]
      exact neg_mem a.2
    have he := hδ e hmem
    subst he
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero] at h0
    rw [Prod.mk_eq_zero]
    exact ⟨Subtype.ext h0, rfl⟩
  have hrange : LinearMap.range L = A ⊔ Submodule.span ℤ (Set.range δ) := by
    rw [LinearMap.range_coprod, Submodule.range_subtype, Fintype.range_linearCombination]
  exact ⟨((LinearEquiv.ofInjective L hinj).trans (LinearEquiv.ofEq _ _ hrange)).symm⟩

variable [Module.IsTorsionFree ℤ G]

/-- **Lemma 11.51.3, part 2, in group form** (Volume 9 of the handbook). Under the hypothesis of `equiv_sup`, if `A` has finite rational rank, then `h(A + ∑ ℤδ_j) = h(A) + r` and `ρ(A + ∑ ℤδ_j) = ρ(A) + r`. -/
theorem freeRank_sup (A : Submodule ℤ G) (hA : Module.rank ℤ A < ℵ₀) {r : ℕ} (δ : Fin r → G)
    (hδ : ∀ e : Fin r → ℤ, ∑ j, e j • δ j ∈ A → e = 0) (p : ℕ) [Fact p.Prime] :
    freeRank (A ⊔ Submodule.span ℤ (Set.range δ) : Submodule ℤ G) = freeRank A + r ∧
      pRank (A ⊔ Submodule.span ℤ (Set.range δ) : Submodule ℤ G) p = pRank A p + r := by
  obtain ⟨e⟩ := equiv_sup A δ hδ
  rw [freeRank_congr e, pRank_congr e, freeRank_prod_pi hA, pRank_prod_pi hA]
  exact ⟨rfl, rfl⟩

/-- **Theorem 11.51.4, part 1, in group form** (Volume 9 of the handbook). Under the hypothesis of `equiv_sup`, `h(A + ∑ ℤδ_j) ≥ r`. -/
theorem le_freeRank_sup (A : Submodule ℤ G) (hA : Module.rank ℤ A < ℵ₀) {r : ℕ} (δ : Fin r → G)
    (hδ : ∀ e : Fin r → ℤ, ∑ j, e j • δ j ∈ A → e = 0) :
    r ≤ freeRank (A ⊔ Submodule.span ℤ (Set.range δ) : Submodule ℤ G) := by
  have := (freeRank_sup A hA δ hδ 2).1
  omega

/-- **Theorem 11.51.4, part 3, in group form** (Volume 9 of the handbook). Let `Γ 0 ≤ Γ 1 ≤ ⋯` be as in `freeRank_tower`, with `Γ k` of finite rational rank, and let `h(Γ 0) < r`. Then no `Γ i` with `i ≤ k` has the form `A + ∑_{j ≤ r} ℤδ_j` of Lemma 11.51.3. -/
theorem not_eq_sup_of_freeRank_lt (Γ : ℕ → Submodule ℤ G) (hle : ∀ i, Γ i ≤ Γ (i + 1)) {n : ℤ}
    (hn : n ≠ 0) (hsmul : ∀ i, ∀ x ∈ Γ (i + 1), n • x ∈ Γ i) {k : ℕ}
    (hk : Module.rank ℤ (Γ k) < ℵ₀) {r : ℕ} (hr : freeRank (Γ 0) < r) :
    ∀ i ≤ k, ¬ ∃ (A : Submodule ℤ G) (δ : Fin r → G),
      (∀ e : Fin r → ℤ, ∑ j, e j • δ j ∈ A → e = 0) ∧ Γ i = A ⊔ Submodule.span ℤ (Set.range δ) := by
  rintro i hi ⟨A, δ, hδ, hΓ⟩
  have hmono : Monotone Γ := monotone_nat_of_le_succ hle
  have hri : Module.rank ℤ (Γ i) < ℵ₀ := (Submodule.rank_mono (hmono hi)).trans_lt hk
  have hA : Module.rank ℤ A < ℵ₀ := by
    refine lt_of_le_of_lt (Submodule.rank_mono ?_) hri
    rw [hΓ]
    exact le_sup_left
  have h1 := le_freeRank_sup A hA δ hδ
  rw [← hΓ, freeRank_tower Γ hle hn hsmul hk i hi] at h1
  omega

end Sup

section Wild

variable {A : Type u} [AddCommGroup A] [Module.IsTorsionFree ℤ A] {p : ℕ} [Fact p.Prime]

/-- **Lemma 11.51.3, part 3, in group form** (Volume 9 of the handbook). Let `A` be torsion-free of rational rank `1`. Then `ρ(A ⊕ ℤ^r) < r + 1` if and only if `A = pA`. In the handbook `A = Γ_F`, `r = m - 1`, and the left side says that `E` is wild. -/
theorem pRank_prod_lt_iff (hA : Module.rank ℤ A = 1) (r : ℕ) :
    pRank (A × (Fin r → ℤ)) p < r + 1 ↔ IsDivisibleBy A p := by
  have hfin : Module.rank ℤ A < ℵ₀ := by rw [hA]; exact Cardinal.one_lt_aleph0
  have := finite_tensor (p := p) hfin
  rw [pRank_prod_pi hfin, ← pRank_eq_zero_iff]
  omega

/-- **Lemma 11.51.3, part 3, the values** (Volume 9 of the handbook). If `A` is torsion-free of finite rational rank and `A = pA`, then `h(A ⊕ ℤ^r) = ρ(A ⊕ ℤ^r) = r`. -/
theorem freeRank_prod_of_divisible (hA : Module.rank ℤ A < ℵ₀) (hdiv : IsDivisibleBy A p)
    (r : ℕ) : freeRank (A × (Fin r → ℤ)) = r ∧ pRank (A × (Fin r → ℤ)) p = r := by
  rw [freeRank_prod_pi hA, pRank_prod_pi hA,
    freeRank_eq_zero_of_divisible (Fact.out : p.Prime).two_le hdiv, pRank_eq_zero_of_divisible hdiv]
  omega

end Wild

section Examples

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- If `Hom(A, ℤ) = 0`, then `h(A ⊕ B) = h(B)`. -/
theorem freeRank_prod_of_subsingleton [Subsingleton (Dual ℤ A)] :
    freeRank (A × B) = freeRank B := by
  let e : (Dual ℤ A × Dual ℤ B) ≃ₗ[ℤ] Dual ℤ B :=
    { LinearMap.snd ℤ (Dual ℤ A) (Dual ℤ B) with
      invFun := fun y => (0, y)
      left_inv := fun x => Prod.ext (Subsingleton.elim _ _) rfl
      right_inv := fun _ => rfl }
  exact ((Module.dualProdDualEquivDual ℤ A B).symm.trans e).finrank_eq

/-- If `A = pA`, then `ρ(A ⊕ B) = ρ(B)`. -/
theorem pRank_prod_of_subsingleton {p : ℕ} [Subsingleton (ZMod p ⊗[ℤ] A)] :
    pRank (A × B) p = pRank B p := by
  let e : ((ZMod p ⊗[ℤ] A) × (ZMod p ⊗[ℤ] B)) ≃ₗ[ZMod p] ZMod p ⊗[ℤ] B :=
    { LinearMap.snd (ZMod p) (ZMod p ⊗[ℤ] A) (ZMod p ⊗[ℤ] B) with
      invFun := fun y => (0, y)
      left_inv := fun x => Prod.ext (Subsingleton.elim _ _) rfl
      right_inv := fun _ => rfl }
  exact ((TensorProduct.prodRight ℤ (ZMod p) (ZMod p) A B).trans e).finrank_eq

/-- The group `ℤ[1/ℓ]`, the localization of `ℤ` away from `ℓ`. -/
abbrev ZInv (ℓ : ℕ) : Type := Localization.Away (ℓ : ℤ)

variable {ℓ : ℕ}

theorem intCast_zInv (n : ℤ) : algebraMap ℤ (ZInv ℓ) n = (n : ZInv ℓ) :=
  eq_intCast _ n

/-- The group `ℤ[1/ℓ]` is `ℓ`-divisible. -/
theorem divisible_zInv : IsDivisibleBy (ZInv ℓ) ℓ := fun x =>
  ⟨IsLocalization.Away.invSelf (S := ZInv ℓ) (ℓ : ℤ) * x, by
    rw [zsmul_eq_mul, ← mul_assoc, ← intCast_zInv, IsLocalization.Away.mul_invSelf, one_mul]⟩

/-- **Theorem 11.51.5, part 3, the first factor** (Volume 9 of the handbook). A homomorphism `ℤ[1/ℓ] → ℤ` is `0`, so `h(ℤ[1/ℓ]) = 0`. -/
theorem freeRank_zInv (hℓ : 2 ≤ ℓ) : freeRank (ZInv ℓ) = 0 :=
  freeRank_eq_zero_of_divisible hℓ divisible_zInv

theorem subsingleton_dual_pi_zInv (hℓ : 2 ≤ ℓ) (m : ℕ) : Subsingleton (Dual ℤ (Fin m → ZInv ℓ)) :=
  subsingleton_dual_of_divisible hℓ (divisible_pi fun _ => divisible_zInv)

variable {p : ℕ} [Fact p.Prime]

/-- **Theorem 11.51.5, part 2, in group form** (Volume 9 of the handbook). The group `Γ = ⊕_{i ≤ m} ℤ[1/p]γ_i` has `h(Γ) = ρ(Γ) = 0`. -/
theorem freeRank_pi_zInv (m : ℕ) :
    freeRank (Fin m → ZInv p) = 0 ∧ pRank (Fin m → ZInv p) p = 0 := by
  have hdiv : IsDivisibleBy (Fin m → ZInv p) p := divisible_pi fun _ => divisible_zInv
  exact ⟨freeRank_eq_zero_of_divisible (Fact.out : p.Prime).two_le hdiv,
    pRank_eq_zero_of_divisible hdiv⟩

/-- **Theorem 11.51.5, part 3, the second factor** (Volume 9 of the handbook). If `p ∤ ℓ`, then `ℤ[1/ℓ]/pℤ[1/ℓ] ≅ ℤ/p`, so `ρ(ℤ[1/ℓ]) = 1`. -/
theorem pRank_zInv (hpℓ : ¬ p ∣ ℓ) : pRank (ZInv ℓ) p = 1 := by
  have hℓ0 : (ℓ : ℤ) ≠ 0 := by
    rintro h
    exact hpℓ (by rw [Int.natCast_eq_zero.mp h]; exact dvd_zero p)
  have hinj : Function.Injective (algebraMap ℤ (ZInv ℓ)) :=
    IsLocalization.injective (ZInv ℓ) (powers_le_nonZeroDivisors_of_noZeroDivisors hℓ0)
  set v : ZMod p ⊗[ℤ] ZInv ℓ := (1 : ZMod p) ⊗ₜ[ℤ] (1 : ZInv ℓ)
  have hv : v ≠ 0 := by
    intro h
    obtain ⟨y, hy⟩ := (one_tmul_eq_zero_iff (1 : ZInv ℓ)).mp h
    obtain ⟨n, a, hna⟩ := IsLocalization.Away.surj (ℓ : ℤ) y
    have h1 : algebraMap ℤ (ZInv ℓ) (p * a) = algebraMap ℤ (ZInv ℓ) ((ℓ : ℤ) ^ n) := by
      rw [map_mul, ← hna, map_pow, ← mul_assoc, intCast_zInv (p : ℤ), ← zsmul_eq_mul, hy, one_mul]
    have h2 : (p : ℤ) ∣ (ℓ : ℤ) ^ n := ⟨a, (hinj h1).symm⟩
    rw [← Nat.cast_pow, Int.natCast_dvd_natCast] at h2
    exact hpℓ ((Fact.out : p.Prime).dvd_of_dvd_pow h2)
  have hone : ∀ x : ZInv ℓ, ∃ c : ZMod p, c • v = (1 : ZMod p) ⊗ₜ[ℤ] x := by
    intro x
    obtain ⟨n, a, hna⟩ := IsLocalization.Away.surj (ℓ : ℤ) x
    have hu : ((ℓ : ZMod p) ^ n) ≠ 0 := pow_ne_zero _ fun h => hpℓ ((ZMod.natCast_eq_zero_iff ℓ p).mp h)
    set c : ℤ := ((((ℓ : ZMod p) ^ n)⁻¹).val : ℤ)
    have hc : ((c * (ℓ : ℤ) ^ n - 1 : ℤ) : ZMod p) = 0 := by
      simp only [c, Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val,
        Int.cast_pow, Int.cast_one]
      rw [inv_mul_cancel₀ hu, sub_self]
    obtain ⟨d, hd⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hc
    have hxa : x * ((ℓ : ℤ) : ZInv ℓ) ^ n = ((a : ℤ) : ZInv ℓ) := by
      rw [← intCast_zInv, ← intCast_zInv, ← map_pow, ← hna, map_pow]
    have key : ((c * (ℓ : ℤ) ^ n - 1 : ℤ) : ZInv ℓ) = (((p : ℤ) * d : ℤ) : ZInv ℓ) := by rw [hd]
    push_cast at key hxa
    have hx : x = (c * a : ℤ) • (1 : ZInv ℓ) - (p : ℤ) • ((d : ZInv ℓ) * x) := by
      rw [zsmul_eq_mul, zsmul_eq_mul, mul_one]
      push_cast
      linear_combination (c : ZInv ℓ) * hxa - x * key
    refine ⟨((c * a : ℤ) : ZMod p), ?_⟩
    rw [hx, tmul_sub, (one_tmul_eq_zero_iff _).mpr ⟨_, rfl⟩, sub_zero, ← intCast_smul_tmul]
  refine (finrank_eq_one_iff_of_nonzero' v hv).mpr fun w => ?_
  have hw : w ∈ Submodule.span (ZMod p) {v} := by
    have hle : Submodule.span (ZMod p) (Set.range fun x : ZInv ℓ => (1 : ZMod p) ⊗ₜ[ℤ] x) ≤
        Submodule.span (ZMod p) {v} := by
      rw [Submodule.span_le]
      rintro _ ⟨x, rfl⟩
      obtain ⟨c, hc⟩ := hone x
      change (1 : ZMod p) ⊗ₜ[ℤ] x ∈ _
      rw [← hc]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    rw [span_one_tmul] at hle
    exact hle Submodule.mem_top
  exact Submodule.mem_span_singleton.mp hw

theorem finite_tensor_zInv (hpℓ : ¬ p ∣ ℓ) : Module.Finite (ZMod p) (ZMod p ⊗[ℤ] ZInv ℓ) :=
  Module.finite_of_finrank_pos (by rw [← pRank, pRank_zInv hpℓ]; exact one_pos)

/-- **Theorem 11.51.5, part 3, in group form** (Volume 9 of the handbook). Let `ℓ ≥ 2` with `p ∤ ℓ`. The group `Γ = ℤ[1/p] ⊕ ℤ[1/ℓ] ⊕ ℤ` has `ρ(Γ) = 2` and `h(Γ) = 1`. -/
theorem freeRank_example_three (hℓ : 2 ≤ ℓ) (hpℓ : ¬ p ∣ ℓ) :
    freeRank (ZInv p × ZInv ℓ × (Fin 1 → ℤ)) = 1 ∧
      pRank (ZInv p × ZInv ℓ × (Fin 1 → ℤ)) p = 2 := by
  have := subsingleton_dual_of_divisible (Fact.out : p.Prime).two_le (divisible_zInv (ℓ := p))
  have := subsingleton_dual_of_divisible hℓ (divisible_zInv (ℓ := ℓ))
  have := subsingleton_tensor_of_divisible (divisible_zInv (ℓ := p))
  have := finite_tensor_zInv hpℓ
  have : Module.Finite (ZMod p) (ZMod p ⊗[ℤ] (Fin 1 → ℤ)) :=
    Module.Finite.equiv (TensorProduct.piScalarRight ℤ (ZMod p) (ZMod p) (Fin 1)).symm
  refine ⟨?_, ?_⟩
  · rw [freeRank_prod_of_subsingleton, freeRank_prod_of_subsingleton, freeRank_pi]
  · rw [pRank_prod_of_subsingleton, pRank_prod_of_finite, pRank_zInv hpℓ, pRank_pi]

/-- **Theorem 11.51.5, part 4, in group form** (Volume 9 of the handbook). The group `Γ = ℤ[1/p]γ_1 ⊕ ℤ[1/p]γ_2 ⊕ ℤγ_3` of `E_3` has `h(Γ) = ρ(Γ) = 1`. -/
theorem freeRank_example_four :
    freeRank ((Fin 2 → ZInv p) × (Fin 1 → ℤ)) = 1 ∧
      pRank ((Fin 2 → ZInv p) × (Fin 1 → ℤ)) p = 1 := by
  have hdiv : IsDivisibleBy (Fin 2 → ZInv p) p := divisible_pi fun _ => divisible_zInv
  have := subsingleton_dual_of_divisible (Fact.out : p.Prime).two_le hdiv
  have := subsingleton_tensor_of_divisible hdiv
  rw [freeRank_prod_of_subsingleton, pRank_prod_of_subsingleton, freeRank_pi, pRank_pi]
  exact ⟨rfl, rfl⟩

/-- **Example 11.51.10, part 6, in group form** (Volume 9 of the handbook). The group `Δ = ℤ[1/p] ⊕ ℤγ_2 ⊕ ℤγ_3` has `h(Δ) = ρ(Δ) = 2`. The equality `Γ_{E_1} = Δ` is the claim of Corollary 6.10.17, and it is not used here. -/
theorem freeRank_example_delta :
    freeRank (ZInv p × (Fin 2 → ℤ)) = 2 ∧ pRank (ZInv p × (Fin 2 → ℤ)) p = 2 := by
  have := subsingleton_dual_of_divisible (Fact.out : p.Prime).two_le (divisible_zInv (ℓ := p))
  have := subsingleton_tensor_of_divisible (divisible_zInv (ℓ := p))
  rw [freeRank_prod_of_subsingleton, pRank_prod_of_subsingleton, freeRank_pi, pRank_pi]
  exact ⟨rfl, rfl⟩

end Examples

section Nilpotent

variable {F E' K : Type*} [Field F] [Field E'] [Field K] [Algebra F E'] [Algebra F K]
  {p : ℕ} [Fact p.Prime] [CharP F p]

/-- **Proposition 11.51.8, part 2** (Volume 9 of the handbook). Let `E` be an `F`-subspace of a field `E'`, let `θ ∈ E' \ E`, and let `θ ^ p = ∑ g_i b_i ^ p` with `g_i ∈ F` and `b_i ∈ E`. Let `K ⊇ F` be a field with elements `c_i` such that `c_i ^ p = g_i`. Then `ξ = θ ⊗ 1 - ∑ b_i ⊗ c_i` is a nonzero nilpotent element of `E' ⊗_F K`: `ξ ^ p = 0` and `ξ ≠ 0`. In the handbook `E = F(z)`, `θ ^ p = a`, `K = F^{1/p}`, and the representation of `a` comes from `E^p[F] = F(z_1^p, …, z_r^p)`. -/
theorem nilpotent_tensor (E : Submodule F E') {θ : E'} (hθ : θ ∉ E) {n : ℕ} (b : Fin n → E')
    (hb : ∀ i, b i ∈ E) (g : Fin n → F) (c : Fin n → K)
    (hc : ∀ i, c i ^ p = algebraMap F K (g i))
    (ha : θ ^ p = ∑ i, algebraMap F E' (g i) * b i ^ p) :
    (θ ⊗ₜ[F] (1 : K) - ∑ i, b i ⊗ₜ[F] c i) ^ p = 0 ∧
      θ ⊗ₜ[F] (1 : K) - ∑ i, b i ⊗ₜ[F] c i ≠ 0 := by
  obtain ⟨f, hf, -⟩ := Submodule.exists_dual_map_eq_bot_of_notMem (p := (⊥ : Submodule F K))
    (x := (1 : K)) (by simp) inferInstance
  let Φ : E' ⊗[F] K →ₗ[F] E' := (TensorProduct.rid F E').toLinearMap ∘ₗ LinearMap.lTensor E' f
  have hΦ : ∀ x y, Φ (x ⊗ₜ[F] y) = f y • x := fun x y => by
    simp [Φ, TensorProduct.rid_tmul]
  have hne : θ ⊗ₜ[F] (1 : K) - ∑ i, b i ⊗ₜ[F] c i ≠ 0 := by
    intro h0
    have h1 := congrArg Φ h0
    rw [map_sub, map_sum, hΦ, map_zero, sub_eq_zero] at h1
    simp only [hΦ] at h1
    apply hθ
    have h2 : θ = (f 1)⁻¹ • ∑ i, f (c i) • b i := by
      rw [← h1, smul_smul, inv_mul_cancel₀ hf, one_smul]
    rw [h2]
    exact E.smul_mem _ (E.sum_mem fun i _ => E.smul_mem _ (hb i))
  have hnt : Nontrivial (E' ⊗[F] K) := by
    refine nontrivial_of_ne ((1 : E') ⊗ₜ[F] (1 : K)) 0 fun h0 => ?_
    have h1 := congrArg Φ h0
    rw [hΦ, map_zero, smul_eq_zero] at h1
    exact h1.elim hf one_ne_zero
  have : CharP (E' ⊗[F] K) p := charP_of_injective_algebraMap (algebraMap F _).injective p
  refine ⟨?_, hne⟩
  rw [sub_pow_char, sum_pow_char, Algebra.TensorProduct.tmul_pow, one_pow, ha,
    TensorProduct.sum_tmul, sub_eq_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.TensorProduct.tmul_pow, hc, ← Algebra.smul_def, Algebra.algebraMap_eq_smul_one,
    TensorProduct.smul_tmul]

end Nilpotent

section Minors

/-- **Corollary 11.51.9, the linear algebra** (Volume 9 of the handbook). Let `w_i` be linearly independent over `F` in an `F`-algebra `E`, let `∑ α_i w_i = κ_1 λ` and `∑ β_i w_i = κ_2 λ` with `κ_1, κ_2 ∈ F` not both `0`. Then `α_i β_j - α_j β_i = 0` for all `i, j`. In the handbook `w_e = z^{pe}`, `dg_e = α_e du_1 + β_e du_2`, `dg = κ_1 du_1 + κ_2 du_2`, and the conclusion says `dg_e ∧ dg_{e'} = 0`. -/
theorem minor_eq_zero {F E ι : Type*} [Field F] [CommRing E] [Algebra F E] [Fintype ι]
    {w : ι → E} (hw : LinearIndependent F w) (α β : ι → F) (lam : E) {κ₁ κ₂ : F}
    (hκ : κ₁ ≠ 0 ∨ κ₂ ≠ 0) (h1 : ∑ i, α i • w i = κ₁ • lam) (h2 : ∑ i, β i • w i = κ₂ • lam)
    (i j : ι) : α i * β j - α j * β i = 0 := by
  have h3 : ∑ i, (κ₂ * α i - κ₁ * β i) • w i = 0 := by
    have : ∑ i, (κ₂ * α i - κ₁ * β i) • w i =
        κ₂ • ∑ i, α i • w i - κ₁ • ∑ i, β i • w i := by
      simp only [Finset.smul_sum, sub_smul, mul_smul, Finset.sum_sub_distrib]
    rw [this, h1, h2, smul_smul, smul_smul, mul_comm, sub_self]
  have h4 := Fintype.linearIndependent_iff.mp hw _ h3
  have hi : κ₂ * α i = κ₁ * β i := sub_eq_zero.mp (h4 i)
  have hj : κ₂ * α j = κ₁ * β j := sub_eq_zero.mp (h4 j)
  rcases hκ with hκ | hκ
  · have : κ₁ * (α i * β j - α j * β i) = 0 := by linear_combination α j * hi - α i * hj
    exact (mul_eq_zero.mp this).resolve_left hκ
  · have : κ₂ * (α i * β j - α j * β i) = 0 := by linear_combination β j * hi - β i * hj
    exact (mul_eq_zero.mp this).resolve_left hκ

variable {R K M : Type*} [CommRing R] [CommRing K] [Algebra R K] [AddCommGroup M] [Module K M]
  [Module R M] {p : ℕ} [CharP K p]

/-- **Corollary 11.51.9, the differential of `a`** (Volume 9 of the handbook). For `a = ∑ g_e y_e ^ p` and each derivation `D`, `D a = ∑ y_e ^ p D g_e`. With `y_e = z^e` this is the formula for `da` in the proof. -/
theorem derivation_sum_pow (D : Derivation R K M) {ι : Type*} (s : Finset ι) (g y : ι → K) :
    D (∑ i ∈ s, g i * y i ^ p) = ∑ i ∈ s, y i ^ p • D (g i) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Derivation.leibniz, T7RationalFields.derivation_pow_eq_zero, smul_zero, zero_add]

/-- **Theorem 11.51.6, part 1, the first claim** (Volume 9 of the handbook). Let `D` be a derivation that kills `A` and `B`, and let `A D y ≠ 0`. Then `f = A y + B` is not a `p`-th power. In the handbook `D = ∂/∂y_j` over `F_j`, so `D y_j = 1` and `A ≠ 0`. -/
theorem not_pow_of_derivation (D : Derivation R K M) {A B y : K} (hA : D A = 0) (hB : D B = 0)
    (hy : A • D y ≠ 0) (c : K) : c ^ p ≠ A * y + B := by
  intro h
  have h1 := congrArg D h
  rw [T7RationalFields.derivation_pow_eq_zero, map_add, Derivation.leibniz, hA, hB, smul_zero,
    add_zero, add_zero] at h1
  exact hy h1.symm

end Minors

section Coset

/-- **Corollary 11.51.7, part 1, the exponent `s`** (Volume 9 of the handbook). If `p ∤ d`, there are `1 ≤ s < p` and `n` with `s d = 1 + p n`. -/
theorem exists_mul_eq_one_add {p : ℕ} (hp : p.Prime) {d : ℕ} (hd : ¬ p ∣ d) :
    ∃ s n : ℕ, 1 ≤ s ∧ s < p ∧ s * d = 1 + p * n := by
  have := Fact.mk hp
  have hd0 : (d : ZMod p) ≠ 0 := fun h => hd ((ZMod.natCast_eq_zero_iff d p).mp h)
  set s := ((d : ZMod p)⁻¹).val with hs
  have hs0 : s ≠ 0 := by
    rw [hs, ZMod.val_ne_zero]
    exact inv_ne_zero hd0
  have hmod : ((s * d : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
    rw [Nat.cast_mul, hs, ZMod.natCast_zmod_val, inv_mul_cancel₀ hd0, Nat.cast_one]
  rw [ZMod.natCast_eq_natCast_iff', Nat.one_mod_eq_one.mpr hp.ne_one] at hmod
  refine ⟨s, s * d / p, Nat.one_le_iff_ne_zero.mpr hs0, ZMod.val_lt _, ?_⟩
  have := Nat.div_add_mod (s * d) p
  omega

/-- **Corollary 11.51.7, part 1, the element `g`** (Volume 9 of the handbook). If `s d = 1 + p n` and `f = y ^ d H`, then `f ^ s = y H ^ s (y ^ n) ^ p`. So `g = f ^ s y ^ {-pn} = y H ^ s`, and `g ∈ E^p(a)` when `f ∈ E^p(a)`. -/
theorem pow_eq_of_mul_eq_one_add {K : Type*} [CommRing K] {p s d n : ℕ}
    (h : s * d = 1 + p * n) (y H : K) : (y ^ d * H) ^ s = y * H ^ s * (y ^ n) ^ p := by
  rw [mul_pow, ← pow_mul, mul_comm d s, h, ← pow_mul, pow_add, pow_one, mul_comm n p]
  ring

/-- **Exercise 3 of Section 11.51, the kernel** (Volume 9 of the handbook). Let `u, v` be coprime. Then `e_1 v - e_2 u = 0` if and only if `e ∈ ℤ(u, v)`. -/
theorem exercise_three_ker {u v : ℤ} (huv : IsCoprime u v) (e : ℤ × ℤ) :
    e.1 * v - e.2 * u = 0 ↔ ∃ t : ℤ, e = t • (u, v) := by
  constructor
  · intro h
    obtain ⟨a, b, hab⟩ := huv
    refine ⟨e.1 * a + e.2 * b, Prod.ext ?_ ?_⟩
    · simp only [Prod.smul_mk, smul_eq_mul]
      linear_combination (-e.1) * hab + b * h
    · simp only [Prod.smul_mk, smul_eq_mul]
      linear_combination (-e.2) * hab - a * h
  · rintro ⟨t, rfl⟩
    simp only [Prod.smul_mk, smul_eq_mul]
    ring

/-- **Exercise 3 of Section 11.51, the surjection** (Volume 9 of the handbook). Let `u, v` be coprime. Then `e ↦ e_1 v - e_2 u` is surjective onto `ℤ`. -/
theorem exercise_three_surj {u v : ℤ} (huv : IsCoprime u v) (m : ℤ) :
    ∃ e : ℤ × ℤ, e.1 * v - e.2 * u = m := by
  obtain ⟨a, b, hab⟩ := huv
  exact ⟨(m * b, -(m * a)), by linear_combination m * hab⟩

/-- **Exercise 3 of Section 11.51** (Volume 9 of the handbook). Let `u, v` be coprime and `L = ℤ(u, v)`. Then `(c + L) ∩ pℤ² ≠ ∅` if and only if `p ∣ c_1 v - c_2 u`. -/
theorem exercise_three {u v : ℤ} (huv : IsCoprime u v) (p : ℤ) (c : ℤ × ℤ) :
    (∃ (t : ℤ) (w : ℤ × ℤ), c + t • (u, v) = p • w) ↔ p ∣ c.1 * v - c.2 * u := by
  constructor
  · rintro ⟨t, w, h⟩
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
    exact ⟨w.1 * v - w.2 * u, by linear_combination v * h1 - u * h2⟩
  · rintro ⟨m, hm⟩
    obtain ⟨a, b, hab⟩ := huv
    refine ⟨-(c.1 * a + c.2 * b), (b * m, -(a * m)), Prod.ext ?_ ?_⟩
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      linear_combination b * hm - c.1 * hab
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      linear_combination -c.2 * hab - a * hm

/-- **Exercise 3 of Section 11.51, the two cases** (Volume 9 of the handbook). For `N = {(1, 0), (0, 1)}` take `L = ℤ(1, -1)` and `c = (1, 0)`: then `c_1 v - c_2 u = -1`, so `c ∉ L + pℤ²` (part 1 of Corollary 11.51.7 applies). For `N = {(p, 0), (0, p)}` take `c = (p, 0)`: then `c ∈ L + pℤ²` (part 2 applies). -/
theorem exercise_three_cases {p : ℤ} (hp : 2 ≤ p) :
    (¬ ∃ (t : ℤ) (w : ℤ × ℤ), ((1, 0) : ℤ × ℤ) + t • ((1, -1) : ℤ × ℤ) = p • w) ∧
      ∃ (t : ℤ) (w : ℤ × ℤ), ((p, 0) : ℤ × ℤ) + t • ((1, -1) : ℤ × ℤ) = p • w := by
  have huv : IsCoprime (1 : ℤ) (-1) := isCoprime_one_left
  refine ⟨?_, (exercise_three huv p _).mpr ⟨-1, by ring⟩⟩
  rw [exercise_three huv p]
  intro h
  have h1 : p ∣ -1 := by simpa using h
  have := Int.le_of_dvd one_pos ((dvd_neg).mp h1)
  omega

/-- **Exercise 4 of Section 11.51** (Volume 9 of the handbook). In a linearly ordered group, let `δ_1 ≠ δ_2`. Then `δ_1 + min(0, γ + δ_2) < δ_2` or `δ_2 + min(0, γ + δ_1) < δ_1`, for each `γ`. In the handbook `γ = ν(g)`, and the two conditions are those of Theorem 11.51.6 for `j = 1` and `j = 2`. -/
theorem exercise_four {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    {δ₁ δ₂ : G} (hδ : δ₁ ≠ δ₂) (γ : G) :
    δ₁ + min 0 (γ + δ₂) < δ₂ ∨ δ₂ + min 0 (γ + δ₁) < δ₁ := by
  rcases lt_or_gt_of_ne hδ with h | h
  · left
    exact lt_of_le_of_lt (add_le_of_nonpos_right (min_le_left _ _)) h
  · right
    exact lt_of_le_of_lt (add_le_of_nonpos_right (min_le_left _ _)) h

/-- **Exercise 6 of Section 11.51** (Volume 9 of the handbook). If `θ ^ p = g z ^ p` and `z ≠ 0`, then `(θ / z) ^ p = g`. So `E(a^{1/p}) = F(g^{1/p})(z)` for `a = g z ^ p`. -/
theorem exercise_six {K : Type*} [Field K] {p : ℕ} {θ g z : K} (hz : z ≠ 0)
    (h : θ ^ p = g * z ^ p) : (θ / z) ^ p = g := by
  rw [div_pow, h, mul_div_assoc, div_self (pow_ne_zero p hz), mul_one]

end Coset

section Hermitian

variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]

variable {R M : Type*} [CommRing R] [Algebra R K] [AddCommGroup M] [Module K M] [Module R M]

omit [Fact p.Prime] in
/-- **Example 11.51.10, part 1** (Volume 9 of the handbook). If `W ^ p + W = U ^ p V + U V ^ p`, then `d(UW) = (W + U V ^ p) dU + U ^ (p + 1) dV`, for each derivation. -/
theorem derivation_UW (D : Derivation R K M) {U V W : K}
    (hc : W ^ p + W = U ^ p * V + U * V ^ p) :
    D (U * W) = (W + U * V ^ p) • D U + U ^ (p + 1) • D V := by
  rw [Derivation.leibniz, T7LineField.derivation_W D hc, smul_add, smul_smul, smul_smul]
  match_scalars <;> ring

omit [Fact p.Prime] [Module R M] in
/-- **Example 11.51.10, part 1, the wedge** (Volume 9 of the handbook). For two derivations `D_1, D_2` with values in `K`, `D_1(UW) D_2 V - D_2(UW) D_1 V = (W + U V ^ p)(D_1 U D_2 V - D_2 U D_1 V)`. This is `d(UW) ∧ dV = (W + U V ^ p) dU ∧ dV`, written with `2 × 2` minors as in `T7LineField.pair_iff_minors`. -/
theorem minor_UW (D₁ D₂ : Derivation R K K) {U V W : K}
    (hc : W ^ p + W = U ^ p * V + U * V ^ p) :
    D₁ (U * W) * D₂ V - D₂ (U * W) * D₁ V = (W + U * V ^ p) * (D₁ U * D₂ V - D₂ U * D₁ V) := by
  rw [derivation_UW D₁ hc, derivation_UW D₂ hc]
  simp only [smul_eq_mul]
  ring

omit [Algebra R K] in
/-- **Example 11.51.10, part 2** (Volume 9 of the handbook). Let `U, V` be algebraically independent over `k` and `W ^ p + W = U ^ p V + U V ^ p`. Then `W + U V ^ p ≠ 0`. The handbook takes `p ≥ 3`. The proof works for each prime `p`, because the coefficient of `U ^ p V` in the relation is `1`. -/
theorem add_ne_zero_of_algebraicIndependent {k : Type*} [Field k] [Algebra k K] {U V W : K}
    (hUV : AlgebraicIndependent k ![U, V]) (hc : W ^ p + W = U ^ p * V + U * V ^ p) :
    W + U * V ^ p ≠ 0 := by
  intro h0
  have hW : W = -(U * V ^ p) := eq_neg_of_add_eq_zero_left h0
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  let P : MvPolynomial (Fin 2) k :=
    MvPolynomial.monomial (Finsupp.single 0 p + Finsupp.single 1 (p ^ 2)) 1 +
      MvPolynomial.monomial (Finsupp.single 0 p + Finsupp.single 1 1) 1 +
      MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 p) 2
  have hmon : ∀ (a b : ℕ) (c : k), MvPolynomial.aeval ![U, V]
      (MvPolynomial.monomial (Finsupp.single 0 a + Finsupp.single 1 b) c) =
        algebraMap k K c * (U ^ a * V ^ b) := fun a b c => by
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_add_index' (fun _ => pow_zero _)
      (fun _ _ _ => pow_add _ _ _)]
    simp [Finsupp.prod_single_index]
  have hP : MvPolynomial.aeval ![U, V] P = 0 := by
    simp only [P, map_add, hmon, map_one, one_mul, map_ofNat, pow_one]
    rw [hW, neg_pow, neg_one_pow_char K p, mul_pow, ← pow_mul, ← sq] at hc
    linear_combination -hc
  have hP0 := hUV.eq_zero_of_aeval_eq_zero P hP
  have hne1 : Finsupp.single (0 : Fin 2) p + Finsupp.single 1 (p ^ 2) ≠
      Finsupp.single 0 p + Finsupp.single 1 1 := by
    intro h
    have := DFunLike.congr_fun h 1
    simp at this
    nlinarith
  have hne3 : Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 p ≠
      Finsupp.single 0 p + Finsupp.single 1 1 := by
    intro h
    have := DFunLike.congr_fun h 0
    simp at this
    omega
  have hcoeff : P.coeff (Finsupp.single 0 p + Finsupp.single 1 1) = 0 := by
    rw [hP0]
    rfl
  simp [P, hne1, hne3] at hcoeff

omit [Fact p.Prime] [CharP K p] in
/-- **Example 11.51.10, parts 3 and 5, the identities** (Volume 9 of the handbook). Let `a_1 = x_2 ^ p U W + x_3 ^ p V`, `θ ^ p = a_1` and `x_3 ≠ 0`. With `q = x_2 / x_3` we get `(θ / x_3) ^ p = q ^ p U W + V`, and `g = x_3 ^ (-p) a_1 = q ^ p U W + V`. -/
theorem div_pow_eq_of_pow {x₂ x₃ U V W θ : K} (hx₃ : x₃ ≠ 0)
    (hθ : θ ^ p = x₂ ^ p * (U * W) + x₃ ^ p * V) :
    (θ / x₃) ^ p = (x₂ / x₃) ^ p * (U * W) + V ∧
      (x₃ ^ p)⁻¹ * (x₂ ^ p * (U * W) + x₃ ^ p * V) = (x₂ / x₃) ^ p * (U * W) + V := by
  have h3 : x₃ ^ p ≠ 0 := pow_ne_zero p hx₃
  refine ⟨?_, ?_⟩
  · rw [div_pow, div_pow, hθ]
    field_simp
  · rw [div_pow]
    field_simp

end Hermitian

end T7FreeRank

end Singularity
