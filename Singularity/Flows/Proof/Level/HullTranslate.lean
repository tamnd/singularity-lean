/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Wound.DichotomySplit
import Singularity.Flows.Proof.Level.Isometric.SupField
import Singularity.Flows.Proof.Level.Isometric.OrthonormalReduce
import Singularity.Flows.Proof.Large.Defs

/-!
# Translates of universal fibres

Part of item F20b of the plan for Statement F (issue #1434). The expansion of a polydisc hull is
moved to a point of a big isometric extension by an automorphism `g` (`Level/HullPoints.lean`).
The third part of the hull field `exists_equiv` asks that `g` keeps the sup norms of the finite
combinations of the expansion: `|∑ g(c_s) ex(h_s)| = |∑ c_s ex(h_s)|`. The route is that the
translate of the expansion to the point is again a universal fibre, now for the moved point
`g ∘ η`, and that two universal fibres for the same point span the same normed space.

Main has no translation `f ↦ f(z + X)` of restricted series yet, so the translate enters as data
`T` with the properties a translation has (`Singularity.Model.IsTranslateOf`): its constant terms
are the moved point, it is constant on the base field, its values are bounded, and it keeps the
sup norms of all finite combinations. The volume theorem for universal fibres enters as the named
hypothesis `Singularity.Model.UniversalFibreVolume`.

## Main definitions

* `Singularity.Model.fibreDet`: the determinant of the linear part of a fibre on a family.
* `Singularity.Model.mapFibre`: a fibre with its coefficients moved by an automorphism.
* `Singularity.Model.UniversalFibreVolume`: the volume theorem, as a named hypothesis.
* `Singularity.Model.IsTranslateOf`: a fibre with the properties of a translate of a family.

## Main results

* `Singularity.Model.IsUniversalFibre.unitNorm_sum_smul_le`: combinations of the values of a
  contractive fibre have sup norm at most that of the same combinations of a universal fibre for
  the same point.
* `Singularity.Model.IsUniversalFibre.unitNorm_sum_smul_eq`: two universal fibres for the same
  point have the same span norms.
* `Singularity.Model.IsUniversalFibre.mapFibre`: moving the coefficients by an isometric
  automorphism keeps a fibre universal.
* `Singularity.Model.IsTranslateOf.isUniversalFibre`: a translate is a universal fibre.
* `Singularity.Model.IsTranslateOf.unitNorm_sum_smul_map`: the automorphism keeps the sup norms
  of the combinations of the expansion.

## Proof

A contractive fibre `Ψ'` factors through a universal fibre `Ψ` for the same point: taking the
identity embedding in the universal property gives `Ψ' = Ψ(τ)` for a family `τ` of integral
series without constant terms. Substitution is linear, so `∑ c Ψ'(h) = (∑ c Ψ(h))(τ)`, and a
substitution of this kind does not increase the sup norm. Exchanging the roles gives equality for
two universal fibres.

If `g` is isometric, `h ↦ g(Ψ(h))` is a universal fibre for `g ∘ η`: a contractive fibre for
`i ∘ g ∘ η` factors through `Ψ` along the isometric embedding `i ∘ g`. Its determinant is
`g(det)`, of the same absolute value, and `∑ g(c) g(Ψ(h)) = g(∑ c Ψ(h))` has the same sup norm as
`∑ c Ψ(h)`.

The translate `T` is contractive: a coefficient of `T(h)` is at most `|T(h)| = |ex(h)| = |Ψ(h)|`,
which is at most `|η(h)| = |g(η(h))|`. When its determinant is at least that of `Ψ`, the volume
theorem, applied against the moved fibre `g(Ψ)`, makes it universal for `g ∘ η`. Then
`|∑ g(c) ex(h)| = |∑ g(c) T(h)| = |∑ g(c) g(Ψ(h))| = |∑ c Ψ(h)| = |∑ c ex(h)|`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by
Bhargav Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026).
-/

open MvPowerSeries NNReal

universe u

noncomputable section

namespace Singularity

namespace Model

open Polydisc Hull

section Defs

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P]

/-- The determinant of the linear part of the fibre `Φ` on the family `y`: the determinant of the
matrix of the linear coefficients of the series `Φ(y_a)`. -/
def fibreDet {m : ℕ} (Φ : K →ₐ[k] MvPowerSeries (Fin m) P) (y : Fin m → K) : P :=
  Matrix.det (Matrix.of fun a b => coeff (Finsupp.single b 1) (Φ (y a)))

/-- The fibre `h ↦ g(Ψ(h))`, with the coefficients of `Ψ` moved by the automorphism `g`. -/
def mapFibre (g : P ≃ₐ[k] P) {σ : Type*} (Ψ : K →ₐ[k] MvPowerSeries σ P) :
    K →ₐ[k] MvPowerSeries σ P :=
  (MvPowerSeries.mapAlgHom (σ := σ) (g : P →ₐ[k] P)).comp Ψ

/-- The values of the moved fibre are the moved values. -/
theorem mapFibre_apply (g : P ≃ₐ[k] P) {σ : Type*} (Ψ : K →ₐ[k] MvPowerSeries σ P) (h : K) :
    mapFibre g Ψ h = MvPowerSeries.map ((g : P →ₐ[k] P) : P →+* P) (Ψ h) :=
  rfl

/-- The determinant of the moved fibre is the moved determinant. -/
theorem fibreDet_mapFibre (g : P ≃ₐ[k] P) {m : ℕ} (Ψ : K →ₐ[k] MvPowerSeries (Fin m) P)
    (y : Fin m → K) : fibreDet (mapFibre g Ψ) y = g (fibreDet Ψ y) := by
  have hM : (Matrix.of fun a b => coeff (Finsupp.single b 1) (mapFibre g Ψ (y a))) =
      ((g : P →ₐ[k] P) : P →+* P).mapMatrix
        (Matrix.of fun a b => coeff (Finsupp.single b 1) (Ψ (y a))) := by
    ext a b
    simp [mapFibre_apply, coeff_map]
  rw [fibreDet, hM, ← RingHom.map_det]
  rfl

end Defs

/-- **The volume theorem for universal fibres**, as a named hypothesis. Over a large valued field,
a contractive fibre over `B` for the point `η` whose linear part on `y` has determinant at least
as large as that of a universal fibre for `η` and `y` is itself a universal fibre. -/
def UniversalFibreVolume (k : Type u) [Field k] : Prop :=
  ∀ (K P : Type u) [Field K] [Field P] [Algebra k K] [Algebra k P] (w : Valuation P ℝ≥0),
    IsLargeValuedField k w → ∀ (m : ℕ) (B : IntermediateField k K) (η : K →ₐ[k] P)
      (y : Fin m → K) (Ψ Ψ' : K →ₐ[k] MvPowerSeries (Fin m) P), IsUniversalFibre w B η y Ψ →
        IsContractiveFibre w B η Ψ' → w (fibreDet Ψ y) ≤ w (fibreDet Ψ' y) →
          IsUniversalFibre w B η y Ψ'

section Span

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P]
  {w : Valuation P ℝ≥0} {B : IntermediateField k K} {η : K →ₐ[k] P} {m : ℕ}

/-- The values of a contractive fibre are bounded on the closed unit polydisc. -/
theorem IsContractiveFibre.isUnitBounded {σ : Type*} {ι : K →ₐ[k] P}
    {Ψ : K →ₐ[k] MvPowerSeries σ P} (hΨ : IsContractiveFibre w B ι Ψ) (h : K) :
    IsUnitBounded w (Ψ h) :=
  isUnitBounded_of_le (hΨ.valuation_coeff_le h)

/-- The sup norm of a value of a contractive fibre is at most the absolute value of its constant
term. -/
theorem IsContractiveFibre.unitNorm_le {σ : Type*} {ι : K →ₐ[k] P}
    {Ψ : K →ₐ[k] MvPowerSeries σ P} (hΨ : IsContractiveFibre w B ι Ψ) (h : K) :
    unitNorm w (Ψ h) ≤ w (ι h) :=
  unitNorm_le_of_forall_le (by positivity) fun u =>
    NNReal.coe_le_coe.2 (hΨ.valuation_coeff_le h u)

/-- A finite combination of series bounded on the closed unit polydisc is bounded there. -/
theorem isUnitBounded_finsetSum_smul {σ ι : Type*} (s : Finset ι) (c : ι → P)
    {f : ι → MvPowerSeries σ P} (hf : ∀ i, IsUnitBounded w (f i)) :
    IsUnitBounded w (∑ i ∈ s, c i • f i) :=
  isUnitBounded_finsetSum s fun i => by
    rw [smul_eq_C_mul]
    exact (isUnitBounded_C (c i)).mul (hf i)

/-- A substitution commutes with finite combinations. -/
theorem subst_finsetSum_smul {σ τ ι : Type*} {a : σ → MvPowerSeries τ P} (ha : HasSubst a)
    (s : Finset ι) (c : ι → P) (f : ι → MvPowerSeries σ P) :
    subst a (∑ i ∈ s, c i • f i) = ∑ i ∈ s, c i • subst a (f i) := by
  simp only [← substAlgHom_apply ha, map_sum, AlgHom.map_smul_of_tower]

/-- **Span norms of fibres.** A finite combination of the values of a contractive fibre has sup
norm at most that of the same combination of the values of a universal fibre for the same point.
-/
theorem IsUniversalFibre.unitNorm_sum_smul_le {y : Fin m → K}
    {Ψ : K →ₐ[k] MvPowerSeries (Fin m) P} (hΨ : IsUniversalFibre w B η y Ψ) {m' : ℕ}
    {Ψ' : K →ₐ[k] MvPowerSeries (Fin m') P} (hΨ' : IsContractiveFibre w B η Ψ') {ι : Type*}
    (s : Finset ι) (c : ι → P) (h : ι → K) :
    unitNorm w (∑ i ∈ s, c i • Ψ' (h i)) ≤ unitNorm w (∑ i ∈ s, c i • Ψ (h i)) := by
  obtain ⟨τ, hτ, hfac⟩ :=
    hΨ.factor P w (AlgHom.id k P) (fun _ => rfl) m' Ψ' (by rwa [AlgHom.id_comp])
  have hτs : HasSubst τ := hasSubst_of_constantCoeff_zero fun l => (hτ l).1
  have hfac' : ∀ x, Ψ' x = subst τ (Ψ x) := fun x => by
    rw [hfac x]
    congr 1
  have hsum : ∑ i ∈ s, c i • Ψ' (h i) = subst τ (∑ i ∈ s, c i • Ψ (h i)) := by
    rw [subst_finsetSum_smul hτs]
    simp only [hfac']
  rw [hsum]
  exact (unitNorm_subst_le (fun l => ⟨(hτ l).2, (hτ l).1⟩)
    (isUnitBounded_finsetSum_smul s c fun i => hΨ.isContractiveFibre.isUnitBounded (h i))).2

/-- Two universal fibres for the same point have the same span norms: the same finite
combinations of their values have the same sup norms. -/
theorem IsUniversalFibre.unitNorm_sum_smul_eq {y : Fin m → K}
    {Ψ : K →ₐ[k] MvPowerSeries (Fin m) P} (hΨ : IsUniversalFibre w B η y Ψ) {m' : ℕ}
    {y' : Fin m' → K} {Ψ' : K →ₐ[k] MvPowerSeries (Fin m') P}
    (hΨ' : IsUniversalFibre w B η y' Ψ') {ι : Type*} (s : Finset ι) (c : ι → P) (h : ι → K) :
    unitNorm w (∑ i ∈ s, c i • Ψ' (h i)) = unitNorm w (∑ i ∈ s, c i • Ψ (h i)) :=
  le_antisymm (hΨ.unitNorm_sum_smul_le hΨ'.isContractiveFibre s c h)
    (hΨ'.unitNorm_sum_smul_le hΨ.isContractiveFibre s c h)

end Span

section Move

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P]
  {w : Valuation P ℝ≥0} {B : IntermediateField k K} {η : K →ₐ[k] P} {m : ℕ} {g : P ≃ₐ[k] P}

/-- Moving the coefficients by `g` takes the combination with coefficients `c` to the combination
with coefficients `g(c)` of the moved values. -/
theorem sum_smul_mapFibre (g : P ≃ₐ[k] P) {σ ι : Type*} (Ψ : K →ₐ[k] MvPowerSeries σ P)
    (s : Finset ι) (c : ι → P) (h : ι → K) :
    ∑ i ∈ s, g (c i) • mapFibre g Ψ (h i) =
      MvPowerSeries.map ((g : P →ₐ[k] P) : P →+* P) (∑ i ∈ s, c i • Ψ (h i)) := by
  simp only [mapFibre_apply, map_sum, smul_eq_C_mul, map_mul, map_C]
  rfl

/-- An isometric automorphism keeps the sup norms of finite combinations, once the coefficients
are moved too. -/
theorem unitNorm_sum_smul_mapFibre (hg : ∀ x, w (g x) = w x) {σ ι : Type*}
    (Ψ : K →ₐ[k] MvPowerSeries σ P) (s : Finset ι) (c : ι → P) (h : ι → K) :
    unitNorm w (∑ i ∈ s, g (c i) • mapFibre g Ψ (h i)) = unitNorm w (∑ i ∈ s, c i • Ψ (h i)) := by
  rw [sum_smul_mapFibre]
  exact unitNorm_map _ (fun x => hg x) _

/-- Moving the coefficients of a contractive fibre by an isometric automorphism `g` gives a
contractive fibre for the moved point `g ∘ ι`. -/
theorem IsContractiveFibre.mapFibre {σ : Type*} {ι : K →ₐ[k] P}
    {Ψ : K →ₐ[k] MvPowerSeries σ P} (hΨ : IsContractiveFibre w B ι Ψ)
    (hg : ∀ x, w (g x) = w x) :
    IsContractiveFibre w B ((g : P →ₐ[k] P).comp ι) (mapFibre g Ψ) where
  constantCoeff_eq h := by simp [mapFibre_apply, hΨ.constantCoeff_eq]
  valuation_coeff_le h u := by
    simpa [mapFibre_apply, coeff_map, hg] using hΨ.valuation_coeff_le h u
  eq_C h hh := by
    rw [mapFibre_apply, hΨ.eq_C h hh, map_C]
    rfl

/-- **Base change along an isometric automorphism.** Moving the coefficients of a universal fibre
by an isometric automorphism `g` gives a universal fibre for the moved point `g ∘ η`. -/
theorem IsUniversalFibre.mapFibre {y : Fin m → K} {Ψ : K →ₐ[k] MvPowerSeries (Fin m) P}
    (hΨ : IsUniversalFibre w B η y Ψ) (hg : ∀ x, w (g x) = w x) :
    IsUniversalFibre w B ((g : P →ₐ[k] P).comp η) y (mapFibre g Ψ) where
  isContractiveFibre := hΨ.isContractiveFibre.mapFibre hg
  det_ne_zero := by
    change fibreDet (Model.mapFibre g Ψ) y ≠ 0
    rw [fibreDet_mapFibre]
    exact (map_ne_zero g).2 hΨ.det_ne_zero
  factor Q _ _ w' i hi m' Ψ' hΨ' := by
    obtain ⟨τ, hτ, hfac⟩ := hΨ.factor Q w' (i.comp (g : P →ₐ[k] P))
      (fun x => by simp [hi, hg]) m' Ψ' (by rwa [AlgHom.comp_assoc])
    refine ⟨τ, hτ, fun h => ?_⟩
    rw [hfac h, mapFibre_apply]
    congr 1

end Move

section Translate

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P]
  {w : Valuation P ℝ≥0} {B : IntermediateField k K} {η : K →ₐ[k] P} {m : ℕ} {g : P ≃ₐ[k] P}

/-- The fibre `T` has the properties of the translate of the family `ex` to the point moved by
`g`: its constant terms are `g(η(h))`, it is constant on `B`, its values are bounded on the closed
unit polydisc, and it keeps the sup norms of all finite combinations of `ex`. -/
structure IsTranslateOf (w : Valuation P ℝ≥0) (B : IntermediateField k K) (g : P ≃ₐ[k] P)
    (η : K →ₐ[k] P) {σ : Type*} (ex : K → MvPowerSeries σ P)
    (T : K →ₐ[k] MvPowerSeries (Fin m) P) : Prop where
  constantCoeff_eq : ∀ h, constantCoeff (T h) = g (η h)
  eq_C : ∀ h ∈ B, T h = C (g (η h))
  isUnitBounded : ∀ h, IsUnitBounded w (T h)
  unitNorm_sum_smul : ∀ (r : ℕ) (c : Fin r → P) (h : Fin r → K),
    unitNorm w (∑ s, c s • T (h s)) = unitNorm w (∑ s, c s • ex (h s))

variable {σ : Type*} {ex : K → MvPowerSeries σ P} {T : K →ₐ[k] MvPowerSeries (Fin m) P}
  {y : Fin m → K} {Ψ : K →ₐ[k] MvPowerSeries (Fin m) P}

/-- A translate of a family with the span norms of a universal fibre for `η` is a contractive
fibre for the moved point `g ∘ η`. -/
theorem IsTranslateOf.isContractiveFibre (hT : IsTranslateOf w B g η ex T)
    (hΨ : IsUniversalFibre w B η y Ψ)
    (hex : ∀ (r : ℕ) (c : Fin r → P) (h : Fin r → K),
      unitNorm w (∑ s, c s • ex (h s)) = unitNorm w (∑ s, c s • Ψ (h s)))
    (hg : ∀ x, w (g x) = w x) :
    IsContractiveFibre w B ((g : P →ₐ[k] P).comp η) T where
  constantCoeff_eq h := hT.constantCoeff_eq h
  valuation_coeff_le h u := by
    have h1 := hT.unitNorm_sum_smul 1 (fun _ => 1) (fun _ => h)
    have h2 := hex 1 (fun _ => 1) (fun _ => h)
    simp only [Fin.sum_univ_one, one_smul] at h1 h2
    have hc := (hT.isUnitBounded h).valuation_coeff_le u
    rw [h1, h2] at hc
    change w (coeff u (T h)) ≤ w (g (η h))
    rw [hg]
    exact_mod_cast hc.trans (hΨ.isContractiveFibre.unitNorm_le h)
  eq_C h hh := hT.eq_C h hh

/-- **The translate of a universal fibre is universal.** Over a large valued field, under the
volume theorem, a translate of a family with the span norms of a universal fibre `Ψ` for `η`,
whose linear part on `y` has determinant at least that of `Ψ`, is a universal fibre for the moved
point `g ∘ η`. -/
theorem IsTranslateOf.isUniversalFibre (hV : UniversalFibreVolume k)
    (hP : IsLargeValuedField k w) (hT : IsTranslateOf w B g η ex T)
    (hΨ : IsUniversalFibre w B η y Ψ)
    (hex : ∀ (r : ℕ) (c : Fin r → P) (h : Fin r → K),
      unitNorm w (∑ s, c s • ex (h s)) = unitNorm w (∑ s, c s • Ψ (h s)))
    (hg : ∀ x, w (g x) = w x) (hdet : w (fibreDet Ψ y) ≤ w (fibreDet T y)) :
    IsUniversalFibre w B ((g : P →ₐ[k] P).comp η) y T :=
  hV K P w hP m B _ y (mapFibre g Ψ) T (hΨ.mapFibre hg) (hT.isContractiveFibre hΨ hex hg)
    (by rwa [fibreDet_mapFibre, hg])

/-- **The automorphism keeps the span norms of the expansion.** Under the hypotheses of
`Singularity.Model.IsTranslateOf.isUniversalFibre`, `|∑ g(c_s) ex(h_s)| = |∑ c_s ex(h_s)|` for
every finite family. -/
theorem IsTranslateOf.unitNorm_sum_smul_map (hV : UniversalFibreVolume k)
    (hP : IsLargeValuedField k w) (hT : IsTranslateOf w B g η ex T)
    (hΨ : IsUniversalFibre w B η y Ψ)
    (hex : ∀ (r : ℕ) (c : Fin r → P) (h : Fin r → K),
      unitNorm w (∑ s, c s • ex (h s)) = unitNorm w (∑ s, c s • Ψ (h s)))
    (hg : ∀ x, w (g x) = w x) (hdet : w (fibreDet Ψ y) ≤ w (fibreDet T y)) (r : ℕ)
    (c : Fin r → P) (h : Fin r → K) :
    unitNorm w (∑ s, g (c s) • ex (h s)) = unitNorm w (∑ s, c s • ex (h s)) := by
  have hU := hT.isUniversalFibre hV hP hΨ hex hg hdet
  calc unitNorm w (∑ s, g (c s) • ex (h s))
      = unitNorm w (∑ s, g (c s) • T (h s)) := (hT.unitNorm_sum_smul r (fun s => g (c s)) h).symm
    _ = unitNorm w (∑ s, g (c s) • mapFibre g Ψ (h s)) :=
      (hΨ.mapFibre hg).unitNorm_sum_smul_eq hU Finset.univ (fun s => g (c s)) h
    _ = unitNorm w (∑ s, c s • Ψ (h s)) := unitNorm_sum_smul_mapFibre hg Ψ Finset.univ c h
    _ = unitNorm w (∑ s, c s • ex (h s)) := (hex r c h).symm

/-- The same statement for an automorphism trivial on the graded ring, which is isometric. -/
theorem IsTranslateOf.unitNorm_sum_smul_map_of_isTrivialOnGraded (hV : UniversalFibreVolume k)
    (hP : IsLargeValuedField k w) (hT : IsTranslateOf w B g η ex T)
    (hΨ : IsUniversalFibre w B η y Ψ)
    (hex : ∀ (r : ℕ) (c : Fin r → P) (h : Fin r → K),
      unitNorm w (∑ s, c s • ex (h s)) = unitNorm w (∑ s, c s • Ψ (h s)))
    (hg : IsTrivialOnGraded w g) (hdet : w (fibreDet Ψ y) ≤ w (fibreDet T y)) (r : ℕ)
    (c : Fin r → P) (h : Fin r → K) :
    unitNorm w (∑ s, g (c s) • ex (h s)) = unitNorm w (∑ s, c s • ex (h s)) :=
  hT.unitNorm_sum_smul_map hV hP hΨ hex hg.valuation_eq hdet r c h

end Translate

end Model

end Singularity
