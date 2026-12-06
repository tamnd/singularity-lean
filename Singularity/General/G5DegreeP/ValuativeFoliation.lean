/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.RegularCenterTowers
import Singularity.Valuation.LocalUniformizationCells
import Mathlib.RingTheory.Derivation.Lie

/-!
# Valuative foliations: the statements G5.1 and G5.2

This file gives the definitions of note 02, Section 7.2 (the foliation route to the degree `p` step): `p`-closed derivations and `p`-closed modules of derivations, the saturation of a foliation on a local ring of the function field, and the two final forms (smooth and multiplicative). It states G5.1 (InsDesc, the descent along one step of degree `p` in model form) as `InsDescInDim`, G5.2 (ValFol, the valuative reduction of `p`-closed vector fields) as `ValFolInDim`, and proves the arrow G5.2 to G5.1 (note 02, Lemmas 7.2.1 and 7.2.2) from three named hypotheses.

* Target: G5.1, G5.2.
* Handbook: Volume 10, Chapter 5.
* Status: the definitions and the cheap lemmas are proved. G5.1 and G5.2 are open for each `m ≥ 4`. G5.2 is a conjecture [Q]. The arrow `insDesc_of_valFol` is proved from the Jacobson correspondence in degree `p` (classical, not in Mathlib), Lemma 7.2.1 (classical) and Lemma 7.2.2 ([U] in note 02). These three are explicit hypotheses.
* Source: note 02, Sections 7.1, 7.2 and 11.3; note 20, Section 6; issue #1270 (G5.2-1); tracking issue #1236.

## Setting

Let `k` be an algebraically closed field of characteristic `p`, let `M/k` be a function field of transcendence degree `m`, and let `V` be a valuation of `M/k` of rank 1 with residue field `k`. This is the class `C(m, k)` of note 02. In Lean, rank 1 is `ringKrullDim V = 1`, and residue field `k` is `Singularity.residueTrdeg k V = 0` (the residue field is algebraic over `k`, so it is `k`). This is the form of `Singularity.LocalUniformizationCellAlgClosed`.

## Main definitions

* `IsPClosedDerivation p D`: `D ^ p = c D` for some `c` (note 02: `D` is `p`-closed).
* `IsPClosed p F`: the module `F` of derivations is closed under the Lie bracket and under `p`-th powers. For `F = A ∙ D` this gives `IsPClosedDerivation p D` (`IsPClosed.isPClosedDerivation`).
* `saturation F R`: the derivations of the subalgebra `R` of `M` that are restrictions of elements of `F`. For `F = M ∙ D` and `R` a regular local ring of `M` this is the module `R ∙ D₁` of note 02.
* `saturate N`: the saturation of a module `N` of derivations of a domain inside the module of all derivations.
* `IsSmoothAt F R` and `IsMultiplicativeAt p F R`: the two final forms of note 02 at the closed point of `R`.
* `centerAlgebra V B`: the local ring of the affine model `B` at the center of `V`, as a `k`-subalgebra of `M`.
* `IsRegularCenterModel V B`: `B ⊆ V` is an affine model of `M/k` with a regular local ring at the center of `V`.
* `InsDescInDim p m` (G5.1) and `ValFolInDim p m` (G5.2).
* `JacobsonDegreeP p`, `SmoothQuotientInDim p m` and `MultiplicativeQuotientInDim p m`: the named hypotheses of the arrow G5.2 to G5.1.

## Main results

* `lie_smul_smul`, `lie_mem_span_singleton`: the module `A ∙ D` is closed under the Lie bracket.
* `IsPClosed.saturation`: the saturation of a `p`-closed module is `p`-closed.
* `smul_mem_saturation_iff`, `saturate_saturation`, `saturate_saturate`: the saturation is saturated, and `saturate` is idempotent.
* `not_isSmoothAt_of_isMultiplicativeAt`: the two final forms exclude each other.
* `isRegularLocalRing_centerAlgebra_iff`, `hasRegularCenter_iff`: the link with `Singularity.HasRegularCenter`.
* `insDesc_of_valFol`: G5.2 gives G5.1, given the three named hypotheses. This is `G6_of_G6'` of note 02, Section 11.3, renamed by note 22.

## The choices

Note 02 writes a regular local ring `R` of `M` with parameters `z₁, ..., z_m`, uses the basis `∂/∂zᵢ` of `Der_k(R)`, writes `D = g D₁` with `D₁ = ∑ bᵢ ∂/∂zᵢ` and `bᵢ` without common factor, and calls `D₁` the saturation. `D₁` is unique up to a unit of `R`. Here the saturation is the module `saturation (M ∙ D) R` of the derivations `E` of `R` with `E = h D` on `R` for some `h ∈ M`. It needs no parameters and no choice. In the setting of note 02 (`R` regular, essentially of finite type over the perfect field `k`) it is the free module `R ∙ D₁`: a derivation `∑ eᵢ ∂/∂zᵢ` of `R` is a multiple of `D` in `M` if and only if `(eᵢ)` is a multiple of `(bᵢ)` in `M`, and then of `(bᵢ)` in `R`, because `R` is factorial and the `bᵢ` have no common factor.

Note 02 calls `D₁` smooth if some `bᵢ` is a unit. Here `IsSmoothAt` asks for `E` in the saturation and `z` in the maximal ideal with `E z` a unit. The two agree: for `z = ∑ zᵢ gᵢ` in the maximal ideal, `D₁ z = ∑ bᵢ gᵢ + ∑ zᵢ D₁ gᵢ`, so `D₁ z` is a unit only if some `bᵢ` is a unit, and `D₁ zᵢ = bᵢ`. An element `E = r D₁` of the saturation with `E z` a unit has `r` a unit.

Note 02 calls `D₁` multiplicative if all `bᵢ` are in the maximal ideal and `c₁` is a unit, where `D₁ ^ p = c₁ D₁`. Here `IsMultiplicativeAt` asks for a generator `E` of the saturation that maps the maximal ideal into itself (by the formula above, this is the condition on the `bᵢ`) and has `E ^ p = c E` with `c` a unit. Note 02 shows ([U, own], with Hochschild's formula) that the condition does not depend on the generator. The definition asks for one generator, so it needs no such argument.

The maximal ideal of a local ring is the set `nonunits`. The definitions use `nonunits`, so they need no instance `IsLocalRing`.

A `p`-th power of a derivation is a derivation in characteristic `p`. `IsPClosed` does not use this fact: it asks for an element of the module that is equal to the `p`-fold composite as a function. `IsPClosedDerivation` does not ask `D ≠ 0`. The statements add `D ≠ 0` where note 02 asks it.

## What is not proved

G5.1 is open for each `m ≥ 4`. For `m ≤ 3` it follows from local uniformization in dimension at most 3. G5.2 is a conjecture [Q] for each `m ≥ 4`. For `m ≤ 3` it should follow from Posva's global result (G3.10) by localization [U]. The Jacobson correspondence is not in Mathlib, and Mathlib has no restricted Lie algebras. Its degree `p` case is the hypothesis `JacobsonDegreeP` (issue #1271, G5.2-1b). Lemma 7.2.1 with the affine model lemma of note 02, Proposition 7.1.1, is the hypothesis `SmoothQuotientInDim` (issues G5.4-1 and G5.1-1). Lemma 7.2.2 is the hypothesis `MultiplicativeQuotientInDim`. Note 02 marks it [U, own].

## References

* Note 02, Sections 7.1, 7.2 and 11.3; note 20, Section 6, G5.1 and G5.2.
* N. Jacobson, *Lectures in abstract algebra III*, Van Nostrand (1964), Chapter IV (the Galois theory of purely inseparable extensions of exponent one).
* C. S. Seshadri, *L'opération de Cartier. Applications*, Séminaire Chevalley 4 (1958/59), Exposé 6.
* Q. Posva, *Resolution of 1-foliations on surfaces and threefolds*, arXiv 2405.05735.
-/

universe u

open IsLocalRing Module

namespace Singularity.General

section PClosed

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

/-- **A `p`-closed derivation** (note 02, Section 7.2): `D ^ p = c D` for some `c ∈ A`, where `D ^ p` is the `p`-fold composite of `D`. Note 02 also asks `D ≠ 0`. This definition does not, and the statements of this file add `D ≠ 0`. -/
def IsPClosedDerivation (p : ℕ) (D : Derivation k A A) : Prop :=
  ∃ c : A, ∀ a : A, (⇑D)^[p] a = c * D a

/-- **A `p`-closed module of derivations** (a foliation): the `A`-submodule `F` of `Der_k(A)` is closed under the Lie bracket and under `p`-th powers. The `p`-th power of `D ∈ F` is the `p`-fold composite of `D`. The definition asks for an element of `F` equal to it as a function, so it does not use that a `p`-th power is a derivation in characteristic `p`. For `F = A ∙ D` this gives `IsPClosedDerivation p D` (`IsPClosed.isPClosedDerivation`). -/
def IsPClosed (p : ℕ) (F : Submodule A (Derivation k A A)) : Prop :=
  (∀ D ∈ F, ∀ E ∈ F, ⁅D, E⁆ ∈ F) ∧ ∀ D ∈ F, ∃ E ∈ F, ∀ a : A, E a = (⇑D)^[p] a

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

/-- **The saturation of a foliation on a subalgebra** (note 02, Section 7.2). Let `F` be an `M`-submodule of `Der_k(M)` and let `R` be a `k`-subalgebra of `M`. The saturation of `F` on `R` is the `R`-module of the derivations `E` of `R` that are restrictions of elements of `F`: there is `G ∈ F` with `G r = E r` for each `r ∈ R`. For `F = M ∙ D` and `R` a regular local ring of `M`, essentially of finite type over the perfect field `k`, it is the free module `R ∙ D₁`, where `D₁` is the saturation of `D` of note 02. The docstring of the file explains this. -/
def saturation (F : Submodule M (Derivation k M M)) (R : Subalgebra k M) :
    Submodule R (Derivation k R R) where
  carrier := {E | ∃ G ∈ F, ∀ r : R, G r = (E r : M)}
  add_mem' := by
    rintro E₁ E₂ ⟨G₁, hG₁, h₁⟩ ⟨G₂, hG₂, h₂⟩
    exact ⟨G₁ + G₂, F.add_mem hG₁ hG₂, fun r => by simp [h₁, h₂]⟩
  zero_mem' := ⟨0, F.zero_mem, fun r => by simp⟩
  smul_mem' := by
    rintro c E ⟨G, hG, h⟩
    exact ⟨(c : M) • G, F.smul_mem _ hG, fun r => by simp [h]⟩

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

/-- **The saturation is smooth at the closed point of `R`** (note 02, Section 7.2: some coefficient `bᵢ` of `D₁` is a unit). There are `E` in the saturation of `F` on `R` and a non-unit `z` of `R` such that `E z` is a unit. In a local ring the non-units are the maximal ideal (`isSmoothAt_iff`). The docstring of the file explains why this is the condition of note 02. -/
def IsSmoothAt (F : Submodule M (Derivation k M M)) (R : Subalgebra k M) : Prop :=
  ∃ E ∈ saturation F R, ∃ z ∈ nonunits R, IsUnit (E z)

/-- **The saturation is multiplicative at the closed point of `R`** (note 02, Section 7.2: all coefficients `bᵢ` of `D₁` are in the maximal ideal and `D₁ ^ p = c₁ D₁` with `c₁` a unit). The saturation of `F` on `R` is generated by one derivation `E`, `E` maps the non-units of `R` to non-units, and `E ^ p = c E` with `c` a unit of `R`. -/
def IsMultiplicativeAt (p : ℕ) (F : Submodule M (Derivation k M M)) (R : Subalgebra k M) : Prop :=
  ∃ E : Derivation k R R, saturation F R = Submodule.span R {E} ∧
    (∀ z ∈ nonunits R, E z ∈ nonunits R) ∧ ∃ c : R, IsUnit c ∧ ∀ z : R, (⇑E)^[p] z = c * E z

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

/-- **The local ring of an affine model at the center of a valuation**, as a `k`-subalgebra of `M`: the ring `T_B` of `Singularity.centerSubring`, the fractions `a / c` with `a, c ∈ B` and `c` a unit of `V`. If `B ⊆ V`, it is the localization of `B` at the center `m_V ∩ B` (`isRegularLocalRing_centerAlgebra_iff`). -/
def centerAlgebra (V : ValuationSubring M) (B : Subalgebra k M) : Subalgebra k M :=
  { centerSubring V B.toSubring with
    algebraMap_mem' := fun c => le_centerSubring B.toSubring (B.algebraMap_mem c) }

/-- The local ring `centerAlgebra V B` is regular if and only if the localization of `B` at the center of `V` is regular. -/
theorem isRegularLocalRing_centerAlgebra_iff (V : ValuationSubring M) (B : Subalgebra k M)
    (h : ∀ b : B, (b : M) ∈ V) :
    IsRegularLocalRing (centerAlgebra V B) ↔
      IsRegularLocalRing (Localization.AtPrime (valuationCenter V B h)) :=
  (isRegularLocalRing_localization_iff B h).symm

/-- **A regular model along `V`**: `B` is an affine model of `M/k` with `B ⊆ V`, and the localization of `B` at the center of `V` is a regular local ring. This is the condition on `A` in `Singularity.HasRegularCenter` (`hasRegularCenter_iff`). -/
def IsRegularCenterModel (V : ValuationSubring M) (B : Subalgebra k M) : Prop :=
  ∃ h : ∀ b : B, (b : M) ∈ V, IsAffineModel B ∧
    IsRegularLocalRing (Localization.AtPrime (valuationCenter V B h))

theorem hasRegularCenter_iff (V : ValuationSubring M) (S : Set M) :
    HasRegularCenter k V S ↔ ∃ B : Subalgebra k M, S ⊆ B ∧ IsRegularCenterModel V B :=
  ⟨fun ⟨A, h, hA, hS, hr⟩ => ⟨A, hS, h, hA, hr⟩, fun ⟨A, hS, h, hA, hr⟩ => ⟨A, h, hA, hS, hr⟩⟩

end Models

section Statements

/-- **G5.1. InsDesc: the descent along one step of degree `p`, model form** (note 20, Section 6; note 02, Section 7.1, `G6_m(p)`). Let `k` be an algebraically closed field of characteristic `p`, let `M/k` be a function field of transcendence degree `m`, and let `V` be a valuation of `M/k` of rank 1 with residue field `k`. Let `M'` be a subfield with `k ⊆ M'`, `M ^ p ⊆ M'` and `[M : M'] = p`, and let `B ⊆ V` be an affine model of `M/k` with a regular local ring at the center of `V`. Then the restriction of `V` to `M'` has a regular center on an affine model of `M'/k` that contains `B ∩ M'`.

Rank 1 is `ringKrullDim V = 1`. Residue field `k` is `residueTrdeg k V = 0`. The containment `B ∩ M' ⊆ A` of the descent model `A` is part of the statement: the set `{x : M' | (x : M) ∈ B}` is the set `S` of `Singularity.HasRegularCenter`, which asks for `S ⊆ A`. Without the containment, no proof of local uniformization from G5.1 is known (handbook Volume 10, Section 5.1; the comment of the G5.1-2 research on issue #1236). It is a definition of a proposition, not an axiom. It is open for each `m ≥ 4`. By note 02, Proposition 7.1.1 [U], it is equivalent to G5 given Temkin's theorem (issue G5.1-1). -/
def InsDescInDim (p m : ℕ) : Prop :=
  ∀ (k M : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field M] [Algebra k M],
    IsFunctionField k M → Algebra.trdeg k M = m →
      ∀ (V : ValuationSubring M) [Algebra k V] [IsScalarTower k V M],
        ringKrullDim V = 1 → residueTrdeg k V = 0 →
          ∀ M' : IntermediateField k M, (∀ x : M, x ^ p ∈ M') → finrank M' M = p →
            ∀ B : Subalgebra k M, IsRegularCenterModel V B →
              HasRegularCenter k (V.comap (algebraMap M' M)) {x : M' | (x : M) ∈ B}

/-- **G5.2. ValFol: valuative reduction of `p`-closed vector fields** (note 20, Section 6; note 02, Section 7.2, `G6'_m(p)`). Let `k`, `M` and `V` be as in `InsDescInDim`. Let `D ≠ 0` be a `p`-closed `k`-derivation of `M`, and let `B ⊆ V` be an affine model of `M/k` with a regular local ring at the center of `V`. Then there is an affine model `B₁ ⊇ B` of `M/k` with `B₁ ⊆ V` and a regular local ring `R` at the center of `V`, such that the saturation of `D` on `R` is smooth or multiplicative.

The saturation of `D` on `R` is `saturation (M ∙ D) R`, and `R` is `centerAlgebra V B₁`. It is a definition of a proposition, not an axiom. It is a conjecture [Q] for each `m ≥ 4`. For `m ≤ 3` it should follow from Posva's global result (G3.10) by localization [U]. -/
def ValFolInDim (p m : ℕ) : Prop :=
  ∀ (k M : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field M] [Algebra k M],
    IsFunctionField k M → Algebra.trdeg k M = m →
      ∀ (V : ValuationSubring M) [Algebra k V] [IsScalarTower k V M],
        ringKrullDim V = 1 → residueTrdeg k V = 0 →
          ∀ D : Derivation k M M, D ≠ 0 → IsPClosedDerivation p D →
            ∀ B : Subalgebra k M, IsRegularCenterModel V B →
              ∃ B₁ : Subalgebra k M, B ≤ B₁ ∧ IsRegularCenterModel V B₁ ∧
                (IsSmoothAt (M ∙ D) (centerAlgebra V B₁) ∨
                  IsMultiplicativeAt p (M ∙ D) (centerAlgebra V B₁))

/-- **The Jacobson correspondence in degree `p`** (named hypothesis, issue #1271, G5.2-1b). Let `p` be a prime, let `k` be a field of characteristic `p`, and let `M'` be an intermediate field of `M/k` with `M ^ p ⊆ M'` and `[M : M'] = p`. Then there is a `p`-closed `k`-derivation `D ≠ 0` of `M` with kernel `M'`.

This is the rank one case of the Jacobson correspondence between the `p`-closed sub-Lie-algebras of `Der(M)` and the purely inseparable subextensions of exponent one (N. Jacobson, *Lectures in abstract algebra III*, Chapter IV). It is classical: `M = M'(a)` with `a ^ p ∈ M'`, and `D = d/da` has `D ^ p = 0` and kernel `M'`. It is not in Mathlib. It is a definition of a proposition, not an axiom. -/
def JacobsonDegreeP (p : ℕ) : Prop :=
  p.Prime → ∀ (k M : Type u) [Field k] [CharP k p] [Field M] [Algebra k M]
    (M' : IntermediateField k M), (∀ x : M, x ^ p ∈ M') → finrank M' M = p →
      ∃ D : Derivation k M M, D ≠ 0 ∧ IsPClosedDerivation p D ∧ ∀ x : M, D x = 0 ↔ x ∈ M'

/-- **The smooth quotient is regular** (named hypothesis; note 02, Lemma 7.2.1, with the affine model lemma of note 02, Proposition 7.1.1). Let `p` be a prime, and let `k`, `M`, `V`, `M'` be as in `InsDescInDim`. Let `D` be a `k`-derivation of `M` with kernel `M'`, and let `B₁ ⊆ V` be an affine model of `M/k` with a regular local ring `R` at the center of `V`. If the saturation of `D` on `R` is smooth, then the restriction of `V` to `M'` has a regular center on an affine model of `M'/k` that contains `B₁ ∩ M'`.

The proof on paper has two steps. Lemma 7.2.1 (Seshadri, Ekedahl, classical): `R ∩ M'` is a regular local ring. The affine model lemma: `B₁ ∩ M'` is an affine model of `M'/k` (`B₁` is finite over `k[B₁ ^ p]`, as `k` is perfect), and its local ring at the center of `V` is `R ∩ M'` (if `z c = b` with `c` a unit of `V`, then `z c ^ p = b c ^ (p - 1)` and `c ^ p ∈ M'`). Issues G5.4-1 and G5.1-1 prove the two steps. It is a definition of a proposition, not an axiom. -/
def SmoothQuotientInDim (p m : ℕ) : Prop :=
  p.Prime → ∀ (k M : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field M] [Algebra k M],
    IsFunctionField k M → Algebra.trdeg k M = m →
      ∀ (V : ValuationSubring M) [Algebra k V] [IsScalarTower k V M],
        ringKrullDim V = 1 → residueTrdeg k V = 0 →
          ∀ M' : IntermediateField k M, (∀ x : M, x ^ p ∈ M') → finrank M' M = p →
            ∀ D : Derivation k M M, (∀ x : M, D x = 0 ↔ x ∈ M') →
              ∀ B₁ : Subalgebra k M, IsRegularCenterModel V B₁ →
                IsSmoothAt (M ∙ D) (centerAlgebra V B₁) →
                  HasRegularCenter k (V.comap (algebraMap M' M)) {x : M' | (x : M) ∈ B₁}

/-- **The multiplicative quotient has a regular model along `V`** (named hypothesis; note 02, Lemma 7.2.2 [U, own], with the affine model lemma of note 02, Proposition 7.1.1). Let `p`, `k`, `M`, `V`, `M'`, `D` and `B₁` be as in `SmoothQuotientInDim`. If the saturation of `D` on the local ring `R` of `B₁` at the center of `V` is multiplicative, then the restriction of `V` to `M'` has a regular center on an affine model of `M'/k` that contains `B₁ ∩ M'`.

The proof on paper in note 02: after a unit factor, `D₁ = ∑ λᵢ yᵢ ∂/∂yᵢ` on the completion of `R` with `λᵢ ∈ 𝔽_p` (linearization of a `μ_p` action), so `R ∩ M'` is a cyclic quotient singularity, and a toroidal modification along `V` is regular at the center. Note 02 marks this [U, own]. It is a definition of a proposition, not an axiom. -/
def MultiplicativeQuotientInDim (p m : ℕ) : Prop :=
  p.Prime → ∀ (k M : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field M] [Algebra k M],
    IsFunctionField k M → Algebra.trdeg k M = m →
      ∀ (V : ValuationSubring M) [Algebra k V] [IsScalarTower k V M],
        ringKrullDim V = 1 → residueTrdeg k V = 0 →
          ∀ M' : IntermediateField k M, (∀ x : M, x ^ p ∈ M') → finrank M' M = p →
            ∀ D : Derivation k M M, (∀ x : M, D x = 0 ↔ x ∈ M') →
              ∀ B₁ : Subalgebra k M, IsRegularCenterModel V B₁ →
                IsMultiplicativeAt p (M ∙ D) (centerAlgebra V B₁) →
                  HasRegularCenter k (V.comap (algebraMap M' M)) {x : M' | (x : M) ∈ B₁}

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
