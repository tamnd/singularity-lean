/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.BoundaryCocycle

/-!
# Integrality of the affine cocycle

In the assembly of Lemma AB in the proof of Statement C (Volume 10, Section 21.3, issue #1435),
a letter `g` acts on the chart by `ω ↦ φ_g(ω)` on the tight residue coordinates and by
`Y′ ↦ S_g Y′ + v_g(ω)` on the non-tight block, up to strict terms. The translations obey the
affine cocycle law `v_{g h} = S_g ḡ(v_h) + v_g ∘ φ_h`. This file proves that the bound
`‖v_{g,i}‖ ≤ ρ_i` passes from the letters to every word.

The statement is pure algebra. Write `A g = S_g ∘ ḡ` and `R h = (· ∘ φ_h)`, both additive maps
of a group `M`, and let `B` be an additive subgroup, the polydisc of radii `ρ`. If every `A g`
and every `R g` keeps `B`, and `v` lies in `B` at the letters, then `v` lies in `B` on the monoid
the letters generate. If `R` is a right action, the same holds on the generated group, since
`R g⁻¹` undoes `R g`.

## Main results

* `Charts.affineCocycle_mem_of_mem_closure`: from the letters to the monoid they generate.
* `Charts.affineCocycle_mem_of_mem_subgroupClosure`: from the letters to the group they
  generate, for `R` a right action.
* `Charts.affineCocycle_mem_evalWord`: every word in the letters and their inverses.
-/

namespace Singularity.Charts

variable {G M : Type*} [AddCommGroup M] {A R : G → M →+ M} {v : G → M} {B : AddSubgroup M}

section Monoid

variable [Monoid G]

/-- An affine cocycle vanishes at `1`. -/
theorem affineCocycle_apply_one (hv : ∀ g h, v (g * h) = A g (v h) + R h (v g))
    (hA1 : A 1 = AddMonoidHom.id M) (hR1 : R 1 = AddMonoidHom.id M) : v 1 = 0 := by
  have h := hv 1 1
  rw [mul_one, hA1, hR1] at h
  simpa using h

/-- The affine cocycle `v (g * h) = A g (v h) + R h (v g)` stays in an additive subgroup `B`
kept by every `A g` and `R g`, from the letters to the monoid they generate. -/
theorem affineCocycle_mem_of_mem_closure (hv : ∀ g h, v (g * h) = A g (v h) + R h (v g))
    (hA1 : A 1 = AddMonoidHom.id M) (hR1 : R 1 = AddMonoidHom.id M)
    (hA : ∀ g, ∀ m ∈ B, A g m ∈ B) (hR : ∀ g, ∀ m ∈ B, R g m ∈ B) {s : Set G}
    (hs : ∀ g ∈ s, v g ∈ B) {g : G} (hg : g ∈ Submonoid.closure s) : v g ∈ B := by
  induction hg using Submonoid.closure_induction with
  | mem x hx => exact hs x hx
  | one => rw [affineCocycle_apply_one hv hA1 hR1]; exact B.zero_mem
  | mul x y _ _ hx hy => rw [hv]; exact B.add_mem (hA x _ hy) (hR y _ hx)

end Monoid

section Group

variable [Group G]

/-- The affine cocycle stays in `B` on the group the letters generate, when `R` is a right
action: the bound at `g⁻¹` comes from `v (g⁻¹ * g) = 0` and `R g⁻¹ ∘ R g = 1`. -/
theorem affineCocycle_mem_of_mem_subgroupClosure
    (hv : ∀ g h, v (g * h) = A g (v h) + R h (v g)) (hA1 : A 1 = AddMonoidHom.id M)
    (hR1 : R 1 = AddMonoidHom.id M) (hRmul : ∀ g h m, R (g * h) m = R h (R g m))
    (hA : ∀ g, ∀ m ∈ B, A g m ∈ B) (hR : ∀ g, ∀ m ∈ B, R g m ∈ B) {s : Set G}
    (hs : ∀ g ∈ s, v g ∈ B) {g : G} (hg : g ∈ Subgroup.closure s) : v g ∈ B := by
  have h1 := affineCocycle_apply_one hv hA1 hR1
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact hs x hx
  | one => rw [h1]; exact B.zero_mem
  | mul x y _ _ hx hy => rw [hv]; exact B.add_mem (hA x _ hy) (hR y _ hx)
  | inv x _ hx =>
    have hRx : R x (v x⁻¹) = -A x⁻¹ (v x) := by
      rw [eq_neg_iff_add_eq_zero, add_comm, ← hv, inv_mul_cancel, h1]
    have hback : v x⁻¹ = R x⁻¹ (R x (v x⁻¹)) := by
      rw [← hRmul, mul_inv_cancel, hR1, AddMonoidHom.id_apply]
    rw [hback, hRx]
    exact hR _ _ (B.neg_mem (hA _ _ hx))

/-- Every word in the letters `f i` and their inverses keeps the affine cocycle in `B`. -/
theorem affineCocycle_mem_evalWord {ι : Type*} (hv : ∀ g h, v (g * h) = A g (v h) + R h (v g))
    (hA1 : A 1 = AddMonoidHom.id M) (hR1 : R 1 = AddMonoidHom.id M)
    (hRmul : ∀ g h m, R (g * h) m = R h (R g m)) (hA : ∀ g, ∀ m ∈ B, A g m ∈ B)
    (hR : ∀ g, ∀ m ∈ B, R g m ∈ B) (f : ι → G) (hf : ∀ i, v (f i) ∈ B)
    (w : List (ι × Bool)) : v (BoundaryCocycle.evalWord f w) ∈ B :=
  affineCocycle_mem_of_mem_subgroupClosure hv hA1 hR1 hRmul hA hR
    (by rintro _ ⟨i, rfl⟩; exact hf i) (BoundaryCocycle.evalWord_mem_closure f w)

end Group

end Singularity.Charts
