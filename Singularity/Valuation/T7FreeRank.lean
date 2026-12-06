/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.LinearAlgebra.Finsupp.Pi
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-!
# The free rank of a value group (Target T7)

Test file.
-/

open Module Cardinal TensorProduct

namespace Singularity

namespace T7FreeRank

section Defs

variable (Γ : Type*) [AddCommGroup Γ]

/-- **Definition 11.51.1, the free rank** (Volume 9 of the handbook). The free rank `h(Γ)` of an abelian group `Γ` is the rank of the group `Hom(Γ, ℤ)`. Lemma 11.51.2, part 1 (`free_finite_dual`), shows that `Hom(Γ, ℤ)` is free of finite rank when `Γ` is torsion-free of finite rational rank. -/
noncomputable def freeRank : ℕ :=
  finrank ℤ (Dual ℤ Γ)

/-- **Definition 11.51.1, the number `ρ(Γ)`** (Volume 9 of the handbook). This is `dim_{𝔽_p} Γ/pΓ`. In Lean the quotient `Γ/pΓ` is the tensor product `𝔽_p ⊗ Γ` (`tmul_eq_zero_iff`). -/
noncomputable def pRank (p : ℕ) : ℕ :=
  finrank (ZMod p) (ZMod p ⊗[ℤ] Γ)

/-- The group `Γ` is `p`-divisible: `Γ = pΓ`. -/
def IsDivisibleBy (n : ℤ) : Prop :=
  ∀ x : Γ, ∃ y : Γ, n • y = x

end Defs

section Dual

variable {Γ : Type*} [AddCommGroup Γ] [Module.IsTorsionFree ℤ Γ]

theorem smul_eq_zero_of_ne {n : ℤ} (hn : n ≠ 0) {x : Γ} (h : n • x = 0) : x = 0 :=
  (smul_eq_zero_iff_right hn).mp h

/-- A homomorphism to `ℤ` that is zero on a set `s` of `Γ` is zero on each element of `Γ` that has a nonzero multiple in the span of `s`. -/
theorem dual_eq_zero_of_smul_mem {s : Set Γ} {φ : Dual ℤ Γ} (hφ : ∀ x ∈ s, φ x = 0) {x : Γ}
    {a : ℤ} (ha : a ≠ 0) (hx : a • x ∈ Submodule.span ℤ s) : φ x = 0 := by
  have h1 : Submodule.span ℤ s ≤ LinearMap.ker φ := Submodule.span_le.mpr hφ
  have h2 := h1 hx
  rw [LinearMap.mem_ker, map_smul, smul_eq_mul] at h2
  exact (mul_eq_zero.mp h2).resolve_left ha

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

end Dual

end T7FreeRank

end Singularity
