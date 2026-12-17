/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Spectrum.PointField

/-!
# The tensor spectrum along an isometric map of the left factor

This file is part of item F33 of the plan for the proof of Statement F (issue #1434), input (f)
of step ET. Let `f : N →ₐ[C] N₂` keep the valuations, `w₂ (f a) = w a`. Composing with
`f ⊗ id : N ⊗[C] N' → N₂ ⊗[C] N'` sends points of the spectrum of `N₂` and `N'` to points of the
spectrum of `N` and `N'`. Every point of the second spectrum arises this way when valued fields
amalgamate: a point `x` is a valued field `F` under `N ⊗[C] N'`, so `N₂` and `F` are two valued
fields over `N`. A common valued field `M` over both receives `N₂ ⊗[C] N'` through `f₁ ⊗ β`,
where `f₁` is the map of `N₂` and `β` the map of `N'` through `F`, and the valuation of `M` on
this map is a point over `x`.

The amalgamation of valued fields is a hypothesis here (`Singularity.Spectrum.ValuedAmalgamation`).
Under it the map of spectra is onto, so a connected spectrum for `N₂` gives a connected spectrum
for `N`.

## Main definitions

* `Singularity.Spectrum.ValuedAmalgamation`: two valued fields over a field, inducing the same
  valuation on it, embed in a common valued field.
* `Singularity.Spectrum.IsConnectedSpectrum C N w`: the tensor spectrum of `N` with every valued
  field over `C` that agrees with `w` on `C` is connected.

## Main results

* `Singularity.Spectrum.comp_map_mem`: points pull back along `f ⊗ id`.
* `Singularity.Spectrum.exists_comp_map_eq`: every point is a pull back, under amalgamation.
* `Singularity.Spectrum.IsConnectedSpectrum.of_isometry`: connected spectra pass from `N₂` to
  `N`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal TensorProduct

universe u

namespace Singularity.Spectrum

/-- **Amalgamation of valued fields.** If ring maps `g₁ : K →+* L₁` and `g₂ : K →+* L₂` pull the
valuations of `L₁` and `L₂` back to the same valuation on `K`, then `L₁` and `L₂` embed in a
common valued field `M`, keeping the valuations and agreeing on `K`. -/
def ValuedAmalgamation : Prop :=
  ∀ (K L₁ L₂ : Type u) [Field K] [Field L₁] [Field L₂] (v₁ : Valuation L₁ ℝ≥0)
    (v₂ : Valuation L₂ ℝ≥0) (g₁ : K →+* L₁) (g₂ : K →+* L₂), v₁.comap g₁ = v₂.comap g₂ →
    ∃ (M : Type u) (_ : Field M) (v : Valuation M ℝ≥0) (f₁ : L₁ →+* M) (f₂ : L₂ →+* M),
      v.comap f₁ = v₁ ∧ v.comap f₂ = v₂ ∧ f₁.comp g₁ = f₂.comp g₂

/-- **Connected tensor spectra.** For every field `N'` over `C` with a valuation `w'` that agrees
with `w` on `C`, the tensor spectrum of `N` and `N'` is connected. -/
def IsConnectedSpectrum (C N : Type u) [Field C] [Field N] [Algebra C N]
    (w : Valuation N ℝ≥0) : Prop :=
  ∀ (N' : Type u) [Field N'] [Algebra C N'] (w' : Valuation N' ℝ≥0),
    w'.comap (algebraMap C N') = w.comap (algebraMap C N) →
      IsConnected (pairSpectrum C N N' w w')

variable {C N N₂ N' : Type u} [Field C] [Field N] [Field N₂] [Field N'] [Algebra C N]
  [Algebra C N₂] [Algebra C N'] {w : Valuation N ℝ≥0} {w₂ : Valuation N₂ ℝ≥0}
  {w' : Valuation N' ℝ≥0}

/-- **Points pull back.** If `f` keeps the valuations, a point `y` for `N₂` and `N'` composed with
`f ⊗ id` is a point for `N` and `N'`. -/
theorem comp_map_mem (f : N →ₐ[C] N₂) (hf : ∀ a, w₂ (f a) = w a) {y : N₂ ⊗[C] N' → ℝ≥0}
    (hy : y ∈ pairSpectrum C N₂ N' w₂ w') :
    (fun t => y (Algebra.TensorProduct.map f (AlgHom.id C N') t)) ∈
      pairSpectrum C N N' w w' := by
  refine comp_mem_pairSpectrum (toValuation hy)
    (Algebra.TensorProduct.map f (AlgHom.id C N')).toRingHom fun a b => ?_
  show y (Algebra.TensorProduct.map f (AlgHom.id C N') (a ⊗ₜ b)) = w a * w' b
  rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, hy.2.2, hf]

/-- **Every point is a pull back.** Under amalgamation of valued fields, each point `x` for `N`
and `N'` is `y ∘ (f ⊗ id)` for a point `y` for `N₂` and `N'`, when `f` keeps the valuations. -/
theorem exists_comp_map_eq (ham : ValuedAmalgamation.{u}) (f : N →ₐ[C] N₂)
    (hf : ∀ a, w₂ (f a) = w a) {x : N ⊗[C] N' → ℝ≥0} (hx : x ∈ pairSpectrum C N N' w w') :
    ∃ y ∈ pairSpectrum C N₂ N' w₂ w',
      (fun t => y (Algebra.TensorProduct.map f (AlgHom.id C N') t)) = x := by
  obtain ⟨F, _, v, φ, hφ⟩ := exists_field_of_mem hx
  let g : N →+* F := φ.comp Algebra.TensorProduct.includeLeftRingHom
  have hg : ∀ a, v (g a) = w a := fun a => by
    show v (φ (a ⊗ₜ 1)) = w a
    rw [hφ, hx.2.2, map_one, mul_one]
  have hcomap : w₂.comap f.toRingHom = v.comap g :=
    Valuation.ext fun a => (hf a).trans (hg a).symm
  obtain ⟨M, _, u, f₁, f₂, h₁, h₂, hc⟩ := ham N N₂ F w₂ v f.toRingHom g hcomap
  have hu₁ : ∀ z, u (f₁ z) = w₂ z := fun z => by rw [← h₁]; rfl
  have hu₂ : ∀ z, u (f₂ z) = v z := fun z => by rw [← h₂]; rfl
  have hfg : ∀ a, f₁ (f a) = f₂ (φ (a ⊗ₜ 1)) := fun a => RingHom.congr_fun hc a
  let : Algebra C M := (f₁.comp (algebraMap C N₂)).toAlgebra
  let F₁ : N₂ →ₐ[C] M := { f₁ with commutes' := fun c => rfl }
  let β : N' →+* M := f₂.comp (φ.comp Algebra.TensorProduct.includeRight.toRingHom)
  have hβ : ∀ c, β (algebraMap C N' c) = algebraMap C M c := fun c => by
    have hsw : (1 : N) ⊗ₜ[C] algebraMap C N' c = algebraMap C N c ⊗ₜ[C] (1 : N') := by
      rw [← Algebra.TensorProduct.algebraMap_apply', Algebra.TensorProduct.algebraMap_apply]
    show f₂ (φ ((1 : N) ⊗ₜ algebraMap C N' c)) = f₁ (algebraMap C N₂ c)
    rw [hsw, ← f.commutes c, hfg]
  let B : N' →ₐ[C] M := { β with commutes' := hβ }
  let Φ := Algebra.TensorProduct.productMap F₁ B
  have hΦ : ∀ t, Φ (Algebra.TensorProduct.map f (AlgHom.id C N') t) = f₂ (φ t) := fun t => by
    induction t using TensorProduct.inductionOn with
    | tmul a b =>
      rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        Algebra.TensorProduct.productMap_apply_tmul]
      show f₁ (f a) * f₂ (φ (1 ⊗ₜ b)) = f₂ (φ (a ⊗ₜ b))
      rw [hfg, ← map_mul, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    | add s t hs ht => simp only [map_add, hs, ht]
  refine ⟨fun t => u (Φ t), comp_mem_pairSpectrum u Φ.toRingHom fun a b => ?_,
    funext fun t => ?_⟩
  · show u (Φ (a ⊗ₜ b)) = w₂ a * w' b
    rw [Algebra.TensorProduct.productMap_apply_tmul, map_mul]
    show u (f₁ a) * u (f₂ (φ (1 ⊗ₜ b))) = w₂ a * w' b
    rw [hu₁, hu₂, hφ, hx.2.2, map_one, one_mul]
  · show u (Φ (Algebra.TensorProduct.map f (AlgHom.id C N') t)) = x t
    rw [hΦ, hu₂, hφ]

/-- **The spectrum is an image.** Under amalgamation of valued fields, the spectrum for `N` and
`N'` is the image of the spectrum for `N₂` and `N'` under composition with `f ⊗ id`. -/
theorem image_comp_map (ham : ValuedAmalgamation.{u}) (f : N →ₐ[C] N₂)
    (hf : ∀ a, w₂ (f a) = w a) :
    (fun y : N₂ ⊗[C] N' → ℝ≥0 => fun t => y (Algebra.TensorProduct.map f (AlgHom.id C N') t)) ''
      pairSpectrum C N₂ N' w₂ w' = pairSpectrum C N N' w w' := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact comp_map_mem f hf hy
  · intro hx
    exact exists_comp_map_eq ham f hf hx

/-- **Connectedness passes to `N`.** Under amalgamation of valued fields, if `f` keeps the
valuations and the spectrum for `N₂` and `N'` is connected, so is the spectrum for `N` and `N'`.
-/
theorem isConnected_of_isometry (ham : ValuedAmalgamation.{u}) (f : N →ₐ[C] N₂)
    (hf : ∀ a, w₂ (f a) = w a) (h : IsConnected (pairSpectrum C N₂ N' w₂ w')) :
    IsConnected (pairSpectrum C N N' w w') := by
  rw [← image_comp_map ham f hf]
  exact h.image _ (continuous_pi fun t => continuous_apply _).continuousOn

/-- **Connected spectra pass to `N`.** Under amalgamation of valued fields, if `f : N →ₐ[C] N₂`
keeps the valuations and `N₂` has connected tensor spectra, so has `N`. -/
theorem IsConnectedSpectrum.of_isometry (ham : ValuedAmalgamation.{u}) (f : N →ₐ[C] N₂)
    (hf : ∀ a, w₂ (f a) = w a) (h : IsConnectedSpectrum C N₂ w₂) :
    IsConnectedSpectrum C N w := by
  intro N' _ _ w' hw'
  have hC : w'.comap (algebraMap C N') = w₂.comap (algebraMap C N₂) := by
    rw [hw']
    refine Valuation.ext fun c => ?_
    show w (algebraMap C N c) = w₂ (algebraMap C N₂ c)
    rw [← f.commutes c, hf]
  exact isConnected_of_isometry ham f hf (h N' w' hC)

end Singularity.Spectrum
