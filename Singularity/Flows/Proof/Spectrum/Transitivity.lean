/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Spectrum.Connected
import Singularity.Flows.Proof.Spectrum.LeftMap

/-!
# Connected tensor spectra in a tower of fields

This file is part of item F33 of the plan for the proof of Statement F (issue #1434), input (f)
of step ET. Let `C → C₁ → E` be a tower of fields, with valuations `w₁` on `C₁` and `wE` on `E`
such that `wE` restricts to `w₁`. If `C₁` has connected tensor spectra over `C` and `E` has
connected tensor spectra over `C₁`, then `E` has connected tensor spectra over `C`.

Fix a valued field `N'` over `C`. Composing with the map `C₁ ⊗[C] N' → E ⊗[C] N'` of the tower
sends the spectrum of `E` and `N'` onto the spectrum of `C₁` and `N'`, which is connected. The
fibre over a point `x` is again a spectrum. The point `x` is a valuation on the field
`pointField hx`, the fraction field of the quotient of `C₁ ⊗[C] N'` by the kernel of `x`, and
this field lies over `C₁`. The ring map `E ⊗[C] N' → E ⊗[C₁] pointField hx` that sends `e ⊗ n`
to `e ⊗ (1 ⊗ n)` carries the spectrum of `E` and `pointField hx` over `C₁` onto the fibre. In
one direction, a point `z` of that spectrum pulls back to a point over `x`. In the other, a
point `y` over `x` is a valuation `vG` on a field `G` composed with a ring map `ψ`. The map `ψ`
on `C₁ ⊗[C] N'` has the kernel of `x`, so it induces an isometric map `θ` of `pointField hx` into
`G`, and `ψ` on `E` together with `θ` give a point `z` whose pull back along the transfer map is
`y`. So each fibre is the image of a connected set, and the criterion of connected fibres
concludes.

## Main definitions

* `Singularity.Spectrum.pointField`: the field of a point of the tensor spectrum of `C₁` and `N'`.
* `Singularity.Spectrum.transferMap`: the ring map `E ⊗[C] N' → E ⊗[C₁] pointField hx`.

## Main results

* `Singularity.Spectrum.inter_preimage_eq_image`: the fibre over a point is the image of a
  spectrum over `C₁`.
* `Singularity.Spectrum.IsConnectedSpectrum.trans`: connected spectra compose along a tower.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal TensorProduct

universe u

namespace Singularity.Spectrum

variable {C C₁ E N' : Type u} [Field C] [Field C₁] [Field E] [Field N'] [Algebra C C₁]
  [Algebra C₁ E] [Algebra C E] [IsScalarTower C C₁ E] [Algebra C N']
  {w₁ : Valuation C₁ ℝ≥0} {wE : Valuation E ℝ≥0} {w' : Valuation N' ℝ≥0}
  {x : C₁ ⊗[C] N' → ℝ≥0}

section PointField

/-- **The field of a point.** The fraction field of the quotient of `C₁ ⊗[C] N'` by the kernel
of a point `x` of the spectrum. -/
abbrev pointField (hx : x ∈ pairSpectrum C C₁ N' w₁ w') : Type u :=
  FractionRing (C₁ ⊗[C] N' ⧸ (toValuation hx).supp)

/-- The nonzero divisors of the quotient lie outside the kernel of the induced valuation, which
is `0`. -/
theorem nonZeroDivisors_le_primeCompl (hx : x ∈ pairSpectrum C C₁ N' w₁ w') :
    nonZeroDivisors (C₁ ⊗[C] N' ⧸ (toValuation hx).supp) ≤
      ((toValuation hx).onQuot le_rfl).supp.primeCompl := by
  intro s hs hs0
  rw [Valuation.supp_quot_supp] at hs0
  exact nonZeroDivisors.ne_zero hs hs0

/-- The valuation of the field of a point, extended from the quotient. -/
noncomputable def pointValuation (hx : x ∈ pairSpectrum C C₁ N' w₁ w') :
    Valuation (pointField hx) ℝ≥0 :=
  ((toValuation hx).onQuot le_rfl).extendToLocalization (nonZeroDivisors_le_primeCompl hx) _

/-- The ring map from `C₁ ⊗[C] N'` to the field of a point. -/
noncomputable def pointMap (hx : x ∈ pairSpectrum C C₁ N' w₁ w') :
    C₁ ⊗[C] N' →+* pointField hx :=
  (algebraMap _ (pointField hx)).comp (Ideal.Quotient.mk (toValuation hx).supp)

/-- The point is the valuation of its field composed with `pointMap`. -/
theorem pointValuation_pointMap (hx : x ∈ pairSpectrum C C₁ N' w₁ w') (t : C₁ ⊗[C] N') :
    pointValuation hx (pointMap hx t) = x t := by
  rw [pointValuation, pointMap, RingHom.comp_apply,
    Valuation.extendToLocalization_apply_map_apply]
  rfl

/-- The field of a point lies over `C₁` through `c ↦ c ⊗ 1`. -/
theorem algebraMap_pointField (hx : x ∈ pairSpectrum C C₁ N' w₁ w') (c : C₁) :
    algebraMap C₁ (pointField hx) c = pointMap hx (c ⊗ₜ 1) :=
  rfl

/-- The valuation of the field of a point restricts to `w₁` on `C₁`. -/
theorem pointValuation_algebraMap (hx : x ∈ pairSpectrum C C₁ N' w₁ w') (c : C₁) :
    pointValuation hx (algebraMap C₁ (pointField hx) c) = w₁ c := by
  rw [algebraMap_pointField, pointValuation_pointMap, hx.2.2, map_one, mul_one]

end PointField

section Transfer

variable (C C₁ E N') in
/-- The map `C₁ ⊗[C] N' → E ⊗[C] N'` of the tower. -/
abbrev towerMap : C₁ ⊗[C] N' →ₐ[C] E ⊗[C] N' :=
  Algebra.TensorProduct.map (IsScalarTower.toAlgHom C C₁ E) (AlgHom.id C N')

/-- The map `n ↦ 1 ⊗ (1 ⊗ n)` from `N'` to `E ⊗[C₁] pointField hx`, over `C`. -/
noncomputable def transferRight (hx : x ∈ pairSpectrum C C₁ N' w₁ w') :
    N' →ₐ[C] E ⊗[C₁] pointField hx :=
  { ((Algebra.TensorProduct.includeRight :
        pointField hx →ₐ[C₁] E ⊗[C₁] pointField hx).toRingHom.comp
      ((pointMap hx).comp (Algebra.TensorProduct.includeRight :
        N' →ₐ[C] C₁ ⊗[C] N').toRingHom)) with
    commutes' := fun c => by
      show (1 : E) ⊗ₜ[C₁] pointMap hx ((1 : C₁) ⊗ₜ[C] algebraMap C N' c) =
        algebraMap C E c ⊗ₜ[C₁] (1 : pointField hx)
      have hsw : (1 : C₁) ⊗ₜ[C] algebraMap C N' c = algebraMap C C₁ c ⊗ₜ[C] (1 : N') := by
        rw [← Algebra.TensorProduct.algebraMap_apply', Algebra.TensorProduct.algebraMap_apply]
      rw [hsw, ← algebraMap_pointField, ← Algebra.TensorProduct.algebraMap_apply',
        Algebra.TensorProduct.algebraMap_apply, ← IsScalarTower.algebraMap_apply C C₁ E c] }

/-- **The transfer map.** The ring map `E ⊗[C] N' → E ⊗[C₁] pointField hx` sending `e ⊗ n` to
`e ⊗ (1 ⊗ n)`. -/
noncomputable def transferMap (hx : x ∈ pairSpectrum C C₁ N' w₁ w') :
    E ⊗[C] N' →+* E ⊗[C₁] pointField hx :=
  (Algebra.TensorProduct.productMap
    (Algebra.TensorProduct.includeLeft : E →ₐ[C] E ⊗[C₁] pointField hx)
    (transferRight hx)).toRingHom

/-- The transfer map on a pure tensor. -/
theorem transferMap_tmul (hx : x ∈ pairSpectrum C C₁ N' w₁ w') (e : E) (n : N') :
    transferMap hx (e ⊗ₜ n) = e ⊗ₜ pointMap hx (1 ⊗ₜ n) := by
  show e ⊗ₜ[C₁] (1 : pointField hx) * (1 : E) ⊗ₜ pointMap hx (1 ⊗ₜ n) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- On the image of `C₁ ⊗[C] N'`, the transfer map is `t ↦ 1 ⊗ t`. -/
theorem transferMap_towerMap (hx : x ∈ pairSpectrum C C₁ N' w₁ w') (t : C₁ ⊗[C] N') :
    transferMap hx (towerMap C C₁ E N' t) = 1 ⊗ₜ pointMap hx t := by
  induction t using TensorProduct.inductionOn with
  | tmul c n =>
    rw [Algebra.TensorProduct.map_tmul, IsScalarTower.toAlgHom_apply, AlgHom.id_apply,
      transferMap_tmul]
    have hcn : (c ⊗ₜ[C] n : C₁ ⊗[C] N') = c ⊗ₜ 1 * (1 ⊗ₜ n) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [hcn, map_mul, ← algebraMap_pointField, ← Algebra.smul_def, ← TensorProduct.smul_tmul,
      ← Algebra.algebraMap_eq_smul_one]
  | add s t hs ht => simp only [map_add, hs, ht, TensorProduct.tmul_add]

/-- **Points pull back along the transfer map.** A point `z` of the spectrum of `E` and
`pointField hx` over `C₁`, composed with the transfer map, is a point of the spectrum of `E` and
`N'` over `C`. -/
theorem comp_transferMap_mem (hx : x ∈ pairSpectrum C C₁ N' w₁ w')
    {z : E ⊗[C₁] pointField hx → ℝ≥0} (hz : z ∈ pairSpectrum C₁ E (pointField hx) wE
      (pointValuation hx)) :
    (fun t => z (transferMap hx t)) ∈ pairSpectrum C E N' wE w' := by
  refine comp_mem_pairSpectrum (toValuation hz) (transferMap hx) fun e n => ?_
  show z (transferMap hx (e ⊗ₜ n)) = wE e * w' n
  rw [transferMap_tmul, hz.2.2, pointValuation_pointMap, hx.2.2, map_one, one_mul]

/-- The pull back of a point `z` along the transfer map lies over `x`. -/
theorem comp_transferMap_towerMap (hx : x ∈ pairSpectrum C C₁ N' w₁ w')
    {z : E ⊗[C₁] pointField hx → ℝ≥0} (hz : z ∈ pairSpectrum C₁ E (pointField hx) wE
      (pointValuation hx)) :
    (fun t => z (transferMap hx (towerMap C C₁ E N' t))) = x := by
  funext t
  show z (transferMap hx (towerMap C C₁ E N' t)) = x t
  rw [transferMap_towerMap, hz.2.2, map_one, one_mul, pointValuation_pointMap]

/-- **Every point over `x` comes from the transfer map.** A point `y` of the spectrum of `E` and
`N'` over `x` is `z ∘ transferMap hx` for a point `z` of the spectrum of `E` and `pointField hx`.
-/
theorem exists_comp_transferMap_eq (hx : x ∈ pairSpectrum C C₁ N' w₁ w')
    {y : E ⊗[C] N' → ℝ≥0} (hy : y ∈ pairSpectrum C E N' wE w')
    (hyx : (fun t => y (towerMap C C₁ E N' t)) = x) :
    ∃ z ∈ pairSpectrum C₁ E (pointField hx) wE (pointValuation hx),
      (fun t => z (transferMap hx t)) = y := by
  obtain ⟨G, _, vG, ψ, hψ⟩ := exists_field_of_mem hy
  have hxy : ∀ t, vG (ψ (towerMap C C₁ E N' t)) = x t := fun t => by rw [hψ, ← hyx]
  let g := Ideal.Quotient.lift (toValuation hx).supp (ψ.comp (towerMap C C₁ E N').toRingHom)
    fun a ha => vG.zero_iff.1 ((hxy a).trans ((Valuation.mem_supp_iff _ _).1 ha))
  have hg : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro d hd
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective d
    have hd' : ψ (towerMap C C₁ E N' a) = 0 := hd
    rw [Ideal.Quotient.eq_zero_iff_mem, Valuation.mem_supp_iff, toValuation_apply, ← hxy, hd',
      map_zero]
  obtain ⟨θ, hθ⟩ : ∃ θ : pointField hx →+* G,
      ∀ t, θ (pointMap hx t) = ψ (towerMap C C₁ E N' t) := by
    refine ⟨IsFractionRing.lift hg, fun t => ?_⟩
    rw [pointMap, RingHom.comp_apply, IsFractionRing.lift_algebraMap]
    rfl
  have hθv : ∀ q, vG (θ q) = pointValuation hx q := by
    intro q
    obtain ⟨a, b, -, rfl⟩ :=
      IsFractionRing.div_surjective (C₁ ⊗[C] N' ⧸ (toValuation hx).supp) q
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective b
    have hs : ∀ r, algebraMap _ (pointField hx) (Ideal.Quotient.mk (toValuation hx).supp r) =
        pointMap hx r := fun r => rfl
    rw [map_div₀, map_div₀, map_div₀, hs, hs, hθ, hθ, hxy, hxy, pointValuation_pointMap,
      pointValuation_pointMap]
  let : Algebra C₁ G := (θ.comp (algebraMap C₁ (pointField hx))).toAlgebra
  let Ψ : E →ₐ[C₁] G :=
    { ψ.comp Algebra.TensorProduct.includeLeftRingHom with
      commutes' := fun c => by
        show ψ (algebraMap C₁ E c ⊗ₜ[C] (1 : N')) = θ (algebraMap C₁ (pointField hx) c)
        rw [algebraMap_pointField, hθ, Algebra.TensorProduct.map_tmul,
          IsScalarTower.toAlgHom_apply, AlgHom.id_apply] }
  let Θ : pointField hx →ₐ[C₁] G := { θ with commutes' := fun c => rfl }
  let Λ := Algebra.TensorProduct.productMap Ψ Θ
  have hΛ : ∀ t, Λ (transferMap hx t) = ψ t := fun t => by
    induction t using TensorProduct.inductionOn with
    | tmul e n =>
      rw [transferMap_tmul]
      show ψ (e ⊗ₜ 1) * θ (pointMap hx (1 ⊗ₜ n)) = ψ (e ⊗ₜ n)
      rw [hθ, Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply, ← map_mul,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    | add s t hs ht => simp only [map_add, hs, ht]
  refine ⟨fun s => vG (Λ s), comp_mem_pairSpectrum vG Λ.toRingHom fun e q => ?_,
    funext fun t => ?_⟩
  · show vG (ψ (e ⊗ₜ 1) * θ q) = wE e * pointValuation hx q
    rw [map_mul, hθv, hψ, hy.2.2, map_one, mul_one]
  · show vG (Λ (transferMap hx t)) = y t
    rw [hΛ, hψ]

/-- **The fibres are spectra.** The points of the spectrum of `E` and `N'` over a point `x` of
the spectrum of `C₁` and `N'` are the pull backs along the transfer map of the points of the
spectrum of `E` and `pointField hx` over `C₁`. -/
theorem inter_preimage_eq_image (hx : x ∈ pairSpectrum C C₁ N' w₁ w') :
    pairSpectrum C E N' wE w' ∩
        (fun y : E ⊗[C] N' → ℝ≥0 => fun t => y (towerMap C C₁ E N' t)) ⁻¹' {x} =
      (fun z : E ⊗[C₁] pointField hx → ℝ≥0 => fun t => z (transferMap hx t)) ''
        pairSpectrum C₁ E (pointField hx) wE (pointValuation hx) := by
  ext y
  constructor
  · rintro ⟨hy, hyx⟩
    obtain ⟨z, hz, rfl⟩ := exists_comp_transferMap_eq hx hy hyx
    exact ⟨z, hz, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨comp_transferMap_mem hx hz, comp_transferMap_towerMap hx hz⟩

end Transfer

/-- **Connected spectra compose along a tower.** If `wE` restricts to `w₁` on `C₁`, `C₁` has
connected tensor spectra over `C` and `E` has connected tensor spectra over `C₁`, then `E` has
connected tensor spectra over `C`. -/
theorem IsConnectedSpectrum.trans (hE : wE.comap (algebraMap C₁ E) = w₁)
    (h₁ : IsConnectedSpectrum C C₁ w₁) (h₂ : IsConnectedSpectrum C₁ E wE) :
    IsConnectedSpectrum C E wE := by
  intro N' _ _ w' hw'
  have hw₁ : ∀ c, wE (algebraMap C₁ E c) = w₁ c := fun c => DFunLike.congr_fun hE c
  have hC : w'.comap (algebraMap C N') = w₁.comap (algebraMap C C₁) := by
    rw [hw']
    refine Valuation.ext fun c => ?_
    show wE (algebraMap C E c) = w₁ (algebraMap C C₁ c)
    rw [IsScalarTower.algebraMap_apply C C₁ E, hw₁]
  have hfib : ∀ x ∈ pairSpectrum C C₁ N' w₁ w', IsConnected (pairSpectrum C E N' wE w' ∩
      (fun y : E ⊗[C] N' → ℝ≥0 => fun t => y (towerMap C C₁ E N' t)) ⁻¹' {x}) := by
    intro x hx
    have hcF : (pointValuation hx).comap (algebraMap C₁ (pointField hx)) =
        wE.comap (algebraMap C₁ E) := by
      rw [hE]
      exact Valuation.ext fun c => pointValuation_algebraMap hx c
    rw [inter_preimage_eq_image hx]
    exact (h₂ _ _ hcF).image _ (continuous_pi fun t => continuous_apply _).continuousOn
  have himg : (fun y : E ⊗[C] N' → ℝ≥0 => fun t => y (towerMap C C₁ E N' t)) ''
      pairSpectrum C E N' wE w' = pairSpectrum C C₁ N' w₁ w' := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact comp_map_mem (IsScalarTower.toAlgHom C C₁ E) hw₁ hy
    · intro hx
      obtain ⟨y, hy, hyx⟩ := (hfib x hx).nonempty
      exact ⟨y, hy, hyx⟩
  exact isConnected_of_image_of_fibres
    (f := fun y : E ⊗[C] N' → ℝ≥0 => fun t => y (towerMap C C₁ E N' t))
    (continuous_pi fun t => continuous_apply _)
    (isCompact_pairSpectrum C E N' wE w') himg (h₁ N' w' hC)
    fun x hx => (hfib x hx).isPreconnected

end Singularity.Spectrum
