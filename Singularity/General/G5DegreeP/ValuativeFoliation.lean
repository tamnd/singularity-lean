/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.General.G5DegreeP.Statements

/-!
# Valuative foliations: the lemmas and the arrow G5.2 to G5.1

This file proves the lemmas on the definitions of `Singularity/General/G5DegreeP/Statements.lean` (note 02, Section 7.2: `p`-closed derivations, the saturation of a foliation and the two final forms), and the arrow G5.2 to G5.1 (note 02, Lemmas 7.2.1 and 7.2.2) from three named hypotheses. The statements G5.1 (`InsDescInDim`) and G5.2 (`ValFolInDim`) and the three hypotheses are in the statement file.

* Target: G5.1, G5.2.
* Handbook: Volume 10, Chapter 5.
* Status: the cheap lemmas are proved. G5.1 and G5.2 are open for each `m ≥ 4`. G5.2 is a conjecture [Q]. The arrow `insDesc_of_valFol` is proved from the Jacobson correspondence in degree `p` (classical, not in Mathlib), Lemma 7.2.1 (classical) and Lemma 7.2.2 ([U] in note 02). These three are explicit hypotheses.
* Source: note 02, Sections 7.1, 7.2 and 11.3; note 20, Section 6; issue #1270 (G5.2-1); tracking issue #1236.

## Main definitions

* `saturate N`: the saturation of a module `N` of derivations of a domain inside the module of all derivations.
* `restrictDerivation G f hf`: the derivation of a subalgebra `R` that a derivation `G` of `M` gives when `G` maps `R` into `R`.

## Main results

* `lie_smul_smul`, `lie_mem_span_singleton`: the module `A ∙ D` is closed under the Lie bracket.
* `IsPClosed.saturation`: the saturation of a `p`-closed module is `p`-closed.
* `smul_mem_saturation_iff`, `saturate_saturation`, `saturate_saturate`: the saturation is saturated, and `saturate` is idempotent.
* `not_isSmoothAt_of_isMultiplicativeAt`: the two final forms exclude each other.
* `isRegularLocalRing_centerAlgebra_iff`, `hasRegularCenter_iff`: the link with `Singularity.HasRegularCenter`.
* `insDesc_of_valFol`: G5.2 gives G5.1, given the three named hypotheses. This is `G6_of_G6'` of note 02, Section 11.3, renamed by note 22.

## References

* Note 02, Sections 7.1, 7.2 and 11.3; note 20, Section 6, G5.1 and G5.2.
-/

universe u

open IsLocalRing Module

namespace Singularity.General

section PClosed

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

/-- The bracket of two multiples of one derivation: `⁅a D, b D⁆ = (a D(b) - b D(a)) D`. -/
theorem lie_smul_smul (a b : A) (D : Derivation k A A) :
    ⁅a • D, b • D⁆ = (a * D b - b * D a) • D := by
  ext x
  simp only [Derivation.commutator_apply, Derivation.smul_apply, smul_eq_mul, Derivation.leibniz]
  ring

/-- **A module of rank one is closed under the bracket.** If `E₁` and `E₂` are multiples of `D`, then so is `⁅E₁, E₂⁆`. -/
theorem lie_mem_span_singleton {D E₁ E₂ : Derivation k A A} (h₁ : E₁ ∈ A ∙ D) (h₂ : E₂ ∈ A ∙ D) :
    ⁅E₁, E₂⁆ ∈ A ∙ D := by
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp h₁
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp h₂
  rw [lie_smul_smul]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self D)

/-- If the module `A ∙ D` is `p`-closed, then `D` is `p`-closed. -/
theorem IsPClosed.isPClosedDerivation {p : ℕ} {D : Derivation k A A} (h : IsPClosed p (A ∙ D)) :
    IsPClosedDerivation p D := by
  obtain ⟨E, hE, hED⟩ := h.2 D (Submodule.mem_span_singleton_self D)
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hE
  exact ⟨c, fun a => by rw [← hED, Derivation.smul_apply, smul_eq_mul]⟩

end PClosed

section Saturate

variable {k R : Type*} [CommRing k] [CommRing R] [IsDomain R] [Algebra k R]

/-- **The saturation of a module of derivations of a domain**: the derivations `E` of `R` with `c E ∈ N` for some `c ≠ 0`. It is the largest submodule of `Der_k(R)` that has the same rank as `N`. -/
def saturate (N : Submodule R (Derivation k R R)) : Submodule R (Derivation k R R) where
  carrier := {E | ∃ c : R, c ≠ 0 ∧ c • E ∈ N}
  add_mem' := by
    rintro E₁ E₂ ⟨c₁, hc₁, h₁⟩ ⟨c₂, hc₂, h₂⟩
    refine ⟨c₁ * c₂, mul_ne_zero hc₁ hc₂, ?_⟩
    have h : (c₁ * c₂) • (E₁ + E₂) = c₂ • c₁ • E₁ + c₁ • c₂ • E₂ := by
      rw [smul_add, smul_smul, smul_smul, mul_comm c₂ c₁]
    rw [h]
    exact N.add_mem (N.smul_mem _ h₁) (N.smul_mem _ h₂)
  zero_mem' := ⟨1, one_ne_zero, by rw [smul_zero]; exact N.zero_mem⟩
  smul_mem' := by
    rintro a E ⟨c, hc, h⟩
    exact ⟨c, hc, by rw [smul_comm]; exact N.smul_mem a h⟩

theorem mem_saturate {N : Submodule R (Derivation k R R)} {E : Derivation k R R} :
    E ∈ saturate N ↔ ∃ c : R, c ≠ 0 ∧ c • E ∈ N :=
  Iff.rfl

theorem le_saturate (N : Submodule R (Derivation k R R)) : N ≤ saturate N :=
  fun E hE => ⟨1, one_ne_zero, by rwa [one_smul]⟩

/-- **`saturate` is idempotent.** -/
theorem saturate_saturate (N : Submodule R (Derivation k R R)) :
    saturate (saturate N) = saturate N :=
  le_antisymm (fun _ ⟨c, hc, d, hd, h⟩ => ⟨d * c, mul_ne_zero hd hc, by rwa [mul_smul]⟩)
    (le_saturate _)

end Saturate

section Saturation

variable {k M : Type*} [Field k] [Field M] [Algebra k M]

theorem mem_saturation {F : Submodule M (Derivation k M M)} {R : Subalgebra k M}
    {E : Derivation k R R} : E ∈ saturation F R ↔ ∃ G ∈ F, ∀ r : R, G r = (E r : M) :=
  Iff.rfl

theorem saturation_mono {F F' : Submodule M (Derivation k M M)} (h : F ≤ F') (R : Subalgebra k M) :
    saturation F R ≤ saturation F' R :=
  fun _ ⟨G, hG, hGE⟩ => ⟨G, h hG, hGE⟩

/-- A derivation `G` of `M` that is equal on `R` to a `k`-linear map `f : R → R` gives a derivation of `R` with the function `f`. -/
def restrictDerivation {R : Subalgebra k M} (G : Derivation k M M) (f : R →ₗ[k] R)
    (hf : ∀ r : R, G r = (f r : M)) : Derivation k R R where
  toLinearMap := f
  map_one_eq_zero' := Subtype.ext <| by
    change ((f 1 : R) : M) = ((0 : R) : M)
    rw [← hf]
    simp
  leibniz' a b := Subtype.ext <| by
    change ((f (a * b) : R) : M) = ((a • f b + b • f a : R) : M)
    rw [← hf, Subalgebra.coe_mul, Derivation.leibniz, hf, hf]
    simp [smul_eq_mul]

theorem restrictDerivation_apply {R : Subalgebra k M} (G : Derivation k M M) (f : R →ₗ[k] R)
    (hf : ∀ r : R, G r = (f r : M)) (r : R) : restrictDerivation G f hf r = f r :=
  rfl

/-- If `G` is equal to `E` on `R`, then each iterate of `G` is equal to the same iterate of `E` on `R`. -/
theorem iterate_apply_eq {R : Subalgebra k M} {G : Derivation k M M} {E : Derivation k R R}
    (h : ∀ r : R, G r = (E r : M)) (n : ℕ) (r : R) : (⇑G)^[n] r = (((⇑E)^[n] r : R) : M) := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, h, ih]

/-- **The saturation of a `p`-closed foliation is `p`-closed.** The bracket of two restrictions is the restriction of the bracket. The `p`-th power of a restriction of `G ∈ F` is the restriction of the element of `F` that is equal to `G ^ p`. -/
theorem IsPClosed.saturation {p : ℕ} {F : Submodule M (Derivation k M M)} (hF : IsPClosed p F)
    (R : Subalgebra k M) : IsPClosed p (saturation F R) := by
  refine ⟨?_, ?_⟩
  · rintro E₁ ⟨G₁, hG₁, h₁⟩ E₂ ⟨G₂, hG₂, h₂⟩
    refine ⟨⁅G₁, G₂⁆, hF.1 G₁ hG₁ G₂ hG₂, fun r => ?_⟩
    simp only [Derivation.commutator_apply, h₁, h₂]
    rfl
  · rintro E ⟨G, hG, h⟩
    obtain ⟨H, hH, hHG⟩ := hF.2 G hG
    have hHR : ∀ r : R, H r = ((((E : R →ₗ[k] R) ^ p) r : R) : M) := fun r => by
      rw [hHG, iterate_apply_eq h, Module.End.pow_apply]
      rfl
    refine ⟨restrictDerivation H _ hHR, ⟨H, hH, hHR⟩, fun r => ?_⟩
    rw [restrictDerivation_apply, Module.End.pow_apply]
    rfl

/-- **The saturation is saturated.** For `c ≠ 0` in `R`, `c E` is in the saturation if and only if `E` is. If `c E` is the restriction of `G ∈ F`, then `E` is the restriction of `c⁻¹ G ∈ F`. -/
theorem smul_mem_saturation_iff {F : Submodule M (Derivation k M M)} {R : Subalgebra k M} {c : R}
    (hc : c ≠ 0) {E : Derivation k R R} : c • E ∈ saturation F R ↔ E ∈ saturation F R := by
  refine ⟨fun ⟨G, hG, h⟩ => ⟨(c : M)⁻¹ • G, F.smul_mem _ hG, fun r => ?_⟩,
    fun h => (saturation F R).smul_mem c h⟩
  have hc' : (c : M) ≠ 0 := by simpa using hc
  rw [Derivation.smul_apply, h, Derivation.smul_apply, smul_eq_mul, smul_eq_mul, Subalgebra.coe_mul,
    inv_mul_cancel_left₀ hc']

/-- **The saturation is equal to its saturation.** -/
theorem saturate_saturation (F : Submodule M (Derivation k M M)) (R : Subalgebra k M) :
    saturate (saturation F R) = saturation F R :=
  le_antisymm (fun _ ⟨_, hc, h⟩ => (smul_mem_saturation_iff hc).1 h) (le_saturate _)

end Saturation

section FinalForms

variable {k M : Type*} [Field k] [Field M] [Algebra k M]

theorem isSmoothAt_iff {F : Submodule M (Derivation k M M)} {R : Subalgebra k M} [IsLocalRing R] :
    IsSmoothAt F R ↔ ∃ E ∈ saturation F R, ∃ z ∈ maximalIdeal R, IsUnit (E z) :=
  Iff.rfl

/-- **The two final forms exclude each other.** If `E` generates the saturation and maps the non-units to non-units, then each element `a E` of the saturation does so too, so `a E z` is not a unit for a non-unit `z`. -/
theorem not_isSmoothAt_of_isMultiplicativeAt {p : ℕ} {F : Submodule M (Derivation k M M)}
    {R : Subalgebra k M} (h : IsMultiplicativeAt p F R) : ¬ IsSmoothAt F R := by
  rintro ⟨E', hE', z, hz, hu⟩
  obtain ⟨E, hsat, hm, -⟩ := h
  rw [hsat] at hE'
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hE'
  rw [Derivation.smul_apply, smul_eq_mul] at hu
  exact hm z hz (isUnit_of_mul_isUnit_right hu)

/-- If `F ≤ F'`, then a smooth saturation of `F` gives a smooth saturation of `F'`. -/
theorem IsSmoothAt.mono {F F' : Submodule M (Derivation k M M)} {R : Subalgebra k M} (h : F ≤ F')
    (hs : IsSmoothAt F R) : IsSmoothAt F' R := by
  obtain ⟨E, hE, z, hz, hu⟩ := hs
  exact ⟨E, saturation_mono h R hE, z, hz, hu⟩

end FinalForms

section Models

variable {k M : Type*} [Field k] [Field M] [Algebra k M]

/-- The local ring `centerAlgebra V B` is regular if and only if the localization of `B` at the center of `V` is regular. -/
theorem isRegularLocalRing_centerAlgebra_iff (V : ValuationSubring M) (B : Subalgebra k M)
    (h : ∀ b : B, (b : M) ∈ V) :
    IsRegularLocalRing (centerAlgebra V B) ↔
      IsRegularLocalRing (Localization.AtPrime (valuationCenter V B h)) :=
  (isRegularLocalRing_localization_iff B h).symm

theorem hasRegularCenter_iff (V : ValuationSubring M) (S : Set M) :
    HasRegularCenter k V S ↔ ∃ B : Subalgebra k M, S ⊆ B ∧ IsRegularCenterModel V B :=
  ⟨fun ⟨A, h, hA, hS, hr⟩ => ⟨A, hS, h, hA, hr⟩, fun ⟨A, hS, h, hA, hr⟩ => ⟨A, h, hA, hS, hr⟩⟩

end Models

section Statements

/-- **G5.2 gives G5.1** (note 02, Section 7.2, the plug-in with Lemmas 7.2.1 and 7.2.2; note 20, arrow 7). Let `p` be a prime. Assume the Jacobson correspondence in degree `p` (`JacobsonDegreeP`), Lemma 7.2.1 (`SmoothQuotientInDim`) and Lemma 7.2.2 (`MultiplicativeQuotientInDim`). These are explicit hypotheses that the library does not prove. Then `ValFolInDim p m` gives `InsDescInDim p m`.

Proof: the Jacobson correspondence gives a `p`-closed derivation `D ≠ 0` of `M` with kernel `M'`. G5.2 gives a regular model `B₁ ⊇ B` along `V` on which the saturation of `D` is smooth or multiplicative. In each case the hypothesis gives a regular center of `V ∩ M'` on an affine model that contains `B₁ ∩ M'`, so it contains `B ∩ M'`. This is `G6_of_G6'` of note 02, Section 11.3. -/
theorem insDesc_of_valFol {p m : ℕ} (hp : p.Prime) (hJ : JacobsonDegreeP.{u} p)
    (hS : SmoothQuotientInDim.{u} p m) (hM : MultiplicativeQuotientInDim.{u} p m)
    (h : ValFolInDim.{u} p m) : InsDescInDim.{u} p m := by
  intro k M _ _ _ _ _ hF htr V _ _ hrk hres M' hpow hfin B hB
  obtain ⟨D, hD0, hDp, hker⟩ := hJ hp k M M' hpow hfin
  obtain ⟨B₁, hBB₁, hB₁, hsm | hmul⟩ := h k M hF htr V hrk hres D hD0 hDp B hB
  · exact (hS hp k M hF htr V hrk hres M' hpow hfin D hker B₁ hB₁ hsm).mono fun x hx => hBB₁ hx
  · exact (hM hp k M hF htr V hrk hres M' hpow hfin D hker B₁ hB₁ hmul).mono fun x hx => hBB₁ hx

end Statements

end Singularity.General
