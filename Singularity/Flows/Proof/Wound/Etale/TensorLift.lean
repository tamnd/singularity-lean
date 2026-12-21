/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Hensel.CompleteExtension
import Singularity.Flows.Proof.Spectrum.PointField
import Singularity.Flows.Proof.Wound.SeparableLocus

/-!
# Points of the tensor spectrum and pairs of isometric maps

This file is part of item F33 of the plan for the proof of Statement F (issue #1434), step ET1
(`Singularity.Wound.TensorNormFromSeparable`). Let `C` be a subfield of a valued field `(N, w)`.
Two maps `σ₁ σ₂ : N → Ω` into a field that agree on `C` give a ring map `N ⊗[C] N → Ω`, the
tensor lift, with `a ⊗ b ↦ σ₁ a * σ₂ b`. When `σ₁` and `σ₂` keep the values of `w` for a
valuation of `Ω`, the values of the tensor lift form a point of the tensor spectrum
(`Singularity.Wound.tensorSpectrum`). Conversely, every point of the tensor spectrum arises in
this way, with `Ω` algebraically closed and sequentially complete.

## Main definitions

* `Singularity.Wound.tensorLift C σ₁ σ₂ h`: the tensor lift.

## Main results

* `Singularity.Wound.tensorLift_mem_tensorSpectrum`: the values of a tensor lift of isometric
  maps are a point of the spectrum.
* `Singularity.Wound.diag_mem_tensorSpectrum`: the diagonal point is a point of the spectrum.
* `Singularity.Wound.exists_tensorLift_of_mem_tensorSpectrum`: every point of the spectrum is
  the value of a tensor lift of isometric maps into an algebraically closed, sequentially
  complete field.

## The proof

A point `x` of the spectrum is `v ∘ φ` for a ring map `φ` from `N ⊗[C] N` to a valued field
(`Singularity.Spectrum.exists_field_of_mem`). The complete algebraically closed extension of that
field
(`Singularity.Hensel.exists_isSequentiallyComplete_isAlgClosed_extension`) is `Ω`, and `σ₁`,
`σ₂` are the composites with `a ↦ a ⊗ 1` and `b ↦ 1 ⊗ b`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal TensorProduct

universe u

namespace Singularity

namespace Wound

variable {N : Type u} [Field N] (C : Subfield N)

section Lift

/-- **The tensor lift.** Two maps `σ₁ σ₂ : N → Ω` agreeing on `C` give the ring map
`N ⊗[C] N → Ω` with `a ⊗ b ↦ σ₁ a * σ₂ b`. -/
noncomputable def tensorLift {Ω : Type*} [Field Ω] (σ₁ σ₂ : N →+* Ω)
    (h : ∀ c ∈ C, σ₁ c = σ₂ c) : N ⊗[C] N →+* Ω :=
  let : Algebra C Ω := (σ₁.comp C.subtype).toAlgebra
  let F₁ : N →ₐ[C] Ω := { σ₁ with commutes' := fun _ => rfl }
  let F₂ : N →ₐ[C] Ω := { σ₂ with commutes' := fun c => (h c c.2).symm }
  (Algebra.TensorProduct.productMap F₁ F₂).toRingHom

variable {C}

@[simp]
theorem tensorLift_tmul {Ω : Type*} [Field Ω] (σ₁ σ₂ : N →+* Ω) (h : ∀ c ∈ C, σ₁ c = σ₂ c)
    (a b : N) : tensorLift C σ₁ σ₂ h (a ⊗ₜ b) = σ₁ a * σ₂ b :=
  rfl

/-- Ring maps out of `N ⊗[C] N` that agree on the pure tensors are equal. -/
theorem ringHom_ext_tmul {R : Type*} [Semiring R] {f g : N ⊗[C] N →+* R}
    (hfg : ∀ a b : N, f (a ⊗ₜ b) = g (a ⊗ₜ b)) : f = g :=
  RingHom.ext fun t => TensorProduct.inductionOn (motive := fun t => f t = g t) t hfg
    fun s t hs ht => by rw [map_add, map_add, hs, ht]

/-- In `N ⊗[C] N` the two copies of an element of `C` agree. -/
theorem tmul_one_eq_one_tmul_of_mem {c : N} (hc : c ∈ C) :
    (c ⊗ₜ[C] (1 : N)) = (1 : N) ⊗ₜ[C] c := by
  have h : c = (⟨c, hc⟩ : C) • (1 : N) := by rw [Algebra.smul_def, mul_one]; rfl
  rw [h, TensorProduct.smul_tmul]

theorem tensorLift_tmul_sub {Ω : Type*} [Field Ω] (σ₁ σ₂ : N →+* Ω)
    (h : ∀ c ∈ C, σ₁ c = σ₂ c) (a : N) :
    tensorLift C σ₁ σ₂ h (a ⊗ₜ 1 - 1 ⊗ₜ a) = σ₁ a - σ₂ a := by
  rw [map_sub, tensorLift_tmul, tensorLift_tmul, map_one, map_one, mul_one, one_mul]

end Lift

section Spectrum

variable {C} {w : Valuation N ℝ≥0}

/-- **Isometric pairs give points of the spectrum.** If `σ₁` and `σ₂` agree on `C` and keep the
values of `w` for a valuation `wΩ` of `Ω`, then `t ↦ wΩ (tensorLift C σ₁ σ₂ h t)` is a point of
the tensor spectrum of `N` over `C`. -/
theorem tensorLift_mem_tensorSpectrum {Ω : Type*} [Field Ω] (wΩ : Valuation Ω ℝ≥0)
    (σ₁ σ₂ : N →+* Ω) (h : ∀ c ∈ C, σ₁ c = σ₂ c) (h₁ : ∀ a, wΩ (σ₁ a) = w a)
    (h₂ : ∀ a, wΩ (σ₂ a) = w a) :
    (fun t => wΩ (tensorLift C σ₁ σ₂ h t)) ∈ tensorSpectrum C N w :=
  Spectrum.comp_mem_pairSpectrum wΩ _ fun a b => by rw [tensorLift_tmul, map_mul, h₁, h₂]

/-- The multiplication map `N ⊗[C] N → N` is the tensor lift of the identity with itself. -/
theorem tensorLift_id : tensorLift C (RingHom.id N) (RingHom.id N) (fun _ _ => rfl) =
    (Algebra.TensorProduct.lmul' C : N ⊗[C] N →ₐ[C] N).toRingHom :=
  ringHom_ext_tmul fun a b => by simp

/-- **The diagonal point** `z ↦ w (a b)` for `z = a ⊗ b` is a point of the spectrum. -/
theorem diag_mem_tensorSpectrum :
    (fun z => w (Algebra.TensorProduct.lmul' C z)) ∈ tensorSpectrum C N w := by
  have h := tensorLift_mem_tensorSpectrum (C := C) w (RingHom.id N) (RingHom.id N)
    (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
  rwa [tensorLift_id] at h

/-- **Points of the spectrum come from isometric pairs.** Every point `x` of the tensor spectrum
of `N` over `C` is `t ↦ wΩ (tensorLift C σ₁ σ₂ h t)` for two maps `σ₁ σ₂` agreeing on `C` and
keeping the values of `w`, into an algebraically closed field `Ω` with a sequentially complete
valuation `wΩ`, in the universe of `N`. -/
theorem exists_tensorLift_of_mem_tensorSpectrum {x : N ⊗[C] N → ℝ≥0}
    (hx : x ∈ tensorSpectrum C N w) :
    ∃ (Ω : Type u) (_ : Field Ω) (_ : IsAlgClosed Ω) (wΩ : Valuation Ω ℝ≥0)
      (σ₁ σ₂ : N →+* Ω) (h : ∀ c ∈ C, σ₁ c = σ₂ c), IsSequentiallyComplete wΩ ∧
        (∀ a, wΩ (σ₁ a) = w a) ∧ (∀ a, wΩ (σ₂ a) = w a) ∧
          ∀ t, x t = wΩ (tensorLift C σ₁ σ₂ h t) := by
  obtain ⟨F, _, vF, φ, hφ⟩ :=
    Spectrum.exists_field_of_mem (C := C) (N := N) (N' := N) (w := w) (w' := w) hx
  obtain ⟨Ω, _, _, wΩ, j, hcs, hj⟩ := Hensel.exists_isSequentiallyComplete_isAlgClosed_extension vF
  let g : N ⊗[C] N →+* Ω := j.comp φ
  have hg : ∀ t, wΩ (g t) = x t := fun t => by
    rw [show g t = j (φ t) from rfl, hj, hφ]
  let σ₁ : N →+* Ω := g.comp Algebra.TensorProduct.includeLeftRingHom
  let σ₂ : N →+* Ω := g.comp (Algebra.TensorProduct.includeRight : N →ₐ[C] N ⊗[C] N).toRingHom
  have hσ₁ : ∀ a, σ₁ a = g (a ⊗ₜ 1) := fun _ => rfl
  have hσ₂ : ∀ b, σ₂ b = g (1 ⊗ₜ b) := fun _ => rfl
  have h : ∀ c ∈ C, σ₁ c = σ₂ c := fun c hc => by
    rw [hσ₁, hσ₂, tmul_one_eq_one_tmul_of_mem hc]
  have hlift : tensorLift C σ₁ σ₂ h = g := ringHom_ext_tmul fun a b => by
    rw [tensorLift_tmul, hσ₁, hσ₂, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      one_mul]
  refine ⟨Ω, inferInstance, inferInstance, wΩ, σ₁, σ₂, h, hcs, fun a => ?_, fun a => ?_,
    fun t => by rw [hlift, hg]⟩
  · rw [hσ₁, hg, hx.2.2, w.map_one, mul_one]
  · rw [hσ₂, hg, hx.2.2, w.map_one, one_mul]

end Spectrum

end Wound

end Singularity
