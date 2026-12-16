/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.Galois.Infinite
import Singularity.Flows.Proof.Wound.Canonical
import Singularity.Flows.Proof.Wound.SeparableClosureLift

/-!
# Descent of canonical curves

This file is step C1-11 of the canonical subgroup C1 of item F41 (S9) of the plan for the proof of
Statement F (issue #1434). Let `J` be a set of polynomials of bounded total degree over a field `κ`
of characteristic `p` that is not wound, and let `K` be the separable closure of `κ`. Over `K` the
image of `J` has a canonical curve `γ'` for the separable maps
(`Singularity.Wound.exists_isCanonicalCurve_of_isSepClosed`). For an automorphism `σ` of `K` over
`κ`, the twist of `γ'` with `T₁ = id`, `T₂ = σ` and `A = 1` says that `σ` fixes every coefficient
of `γ'`, so `γ'` comes from a curve `γ` over `κ`. This curve is canonical for the maps `T : κ → E`
that extend to a separable map of separable closures: given such a `T₁` and any `T₂`, extend `T₂`
to the separable closures by `IsSepClosed.lift`, which needs no separability of `T₂`, and read the
twist of `γ` off that of `γ'`.

## Main definitions

* `Singularity.Wound.SepDesc p`: the maps `T : κ → E` that extend to a separable map of the
  separable closures.
* `Singularity.Wound.canonicalCurve p hJ hW`, `Singularity.Wound.canonicalPivot p hJ hW`: a chosen
  canonical curve over `κ` and its pivot.

## Main results

* `Singularity.Wound.spanMap_image_map`, `Singularity.Wound.BoundedTotalDegree.image_map`: the
  image of `J` under a change of coefficients.
* `Singularity.Wound.exists_isCanonicalCurve_of_not_isWound`: a set of bounded total degree that is
  not wound has a canonical curve over `κ` for the maps in `SepDesc p`.
* `Singularity.Wound.exists_isCanonicalCurve_of_isAbsolutePBasis`: if `u` is an absolute `p`-basis
  of `κ`, the curve is canonical for the maps sending `u` to an absolute `p`-basis.
* `Singularity.Wound.exists_isAdditiveCurve_of_not_isWound`: a set of bounded total degree that is
  not wound is stabilized by a lower unitriangular additive curve over `κ` other than `1`.
* `Singularity.Wound.isCanonicalCurve_canonicalCurve`,
  `Singularity.Wound.isCanonicalCurve_canonicalCurve_of_isAbsolutePBasis`: the chosen curve is
  canonical at its pivot.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Polynomial

namespace Singularity

namespace Wound

universe u

variable {m : ℕ}

section Image

variable {κ L E : Type*} [CommRing κ] [CommRing L] [CommRing E]

/-- The span over `E` of the image of `T(J)` under `T'` is the span of the image of `J` under
`T' ∘ T`. -/
theorem spanMap_image_map (T : κ →+* L) (T' : L →+* E) (J : Set (MvPolynomial (Fin m) κ)) :
    spanMap T' (MvPolynomial.map T '' J) = spanMap (T'.comp T) J := by
  rw [spanMap, spanMap, Set.image_image]
  simp only [MvPolynomial.map_map]

/-- The image of a set of bounded total degree under a change of coefficients has bounded total
degree. -/
theorem BoundedTotalDegree.image_map (T : κ →+* L) {J : Set (MvPolynomial (Fin m) κ)}
    (hJ : BoundedTotalDegree J) : BoundedTotalDegree (MvPolynomial.map T '' J) := by
  obtain ⟨N, hN⟩ := hJ
  refine ⟨N, ?_⟩
  rintro _ ⟨G, hG, rfl⟩
  exact (totalDegree_map_le T G).trans (hN G hG)

/-- A matrix stabilizes the image of `T(J)` under `T'` exactly when it stabilizes the image of `J`
under `T' ∘ T`. -/
theorem stabilizes_image_map_iff (T : κ →+* L) {T' : L →+* E} {J : Set (MvPolynomial (Fin m) κ)}
    {g : Matrix (Fin m) (Fin m) E} :
    Stabilizes T' (MvPolynomial.map T '' J) g ↔ Stabilizes (T'.comp T) J g := by
  simp only [Stabilizes, spanMap_image_map]

/-- A matrix carries the image of `T(J)` under `T₂` to that under `T₁` exactly when it carries the
image of `J` under `T₂ ∘ T` to that under `T₁ ∘ T`. -/
theorem carries_image_map_iff (T : κ →+* L) {T₁ T₂ : L →+* E} {J : Set (MvPolynomial (Fin m) κ)}
    {A : Matrix (Fin m) (Fin m) E} :
    Carries T₁ T₂ (MvPolynomial.map T '' J) A ↔ Carries (T₁.comp T) (T₂.comp T) J A := by
  simp only [Carries, spanMap_image_map]

/-- A matrix of polynomials over `L` whose coefficients lie in the image of `T : κ → L` is the
image of a matrix of polynomials over `κ`. -/
theorem exists_map_eq_of_coeff_mem_range (T : κ →+* L) {c : Matrix (Fin m) (Fin m) L[X]}
    (h : ∀ a l i, (c a l).coeff i ∈ Set.range T) :
    ∃ γ : Matrix (Fin m) (Fin m) κ[X], γ.map (Polynomial.map T) = c := by
  have : ∀ a l, ∃ f : κ[X], f.map T = c a l := fun a l =>
    (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 (h a l))
  choose γ hγ using this
  exact ⟨Matrix.of γ, Matrix.ext fun a l => hγ a l⟩

end Image

variable {κ : Type u} [Field κ]

/-- **Separable descent data.** The maps `T : κ → E` that extend to a separable map of separable
closures. -/
def SepDesc (p : ℕ) : ∀ (E : Type u) [Field E], (κ →+* E) → Prop := fun E _ T =>
  ∃ T' : SeparableClosure κ →+* SeparableClosure E, IsSeparableHom p T' ∧
    ∀ x, T' (algebraMap κ _ x) = algebraMap E _ (T x)

/-- **Canonical curves descend** (step C1-11 of the canonical subgroup). A set of bounded total
degree over a field of characteristic `p` that is not wound has a canonical curve over `κ` for the
maps that extend to a separable map of separable closures. -/
theorem exists_isCanonicalCurve_of_not_isWound {p : ℕ} [Fact p.Prime] [CharP κ p]
    {J : Set (MvPolynomial (Fin m) κ)} (hJ : BoundedTotalDegree J) (hW : ¬ IsWound J) :
    ∃ γ a₀ l₀, IsCanonicalCurve (SepDesc p) J γ a₀ l₀ := by
  have hp : p.Prime := Fact.out
  set K := SeparableClosure κ
  set ι := algebraMap κ K
  have : CharP K p := charP_of_injective_ringHom ι.injective p
  unfold IsWound IsWoundOver at hW
  push Not at hW
  obtain ⟨γ₀, hu, hs, h0, hne⟩ := hW
  have hs' : Stabilizes C (MvPolynomial.map ι '' J) γ₀ := (stabilizes_image_map_iff ι).2 hs
  have h0' : coeffMatrix γ₀ 0 = 1 := by rw [coeffMatrix_zero_eq, h0]
  obtain ⟨γ', a₀, l₀, hγ'⟩ := exists_isCanonicalCurve_of_isSepClosed (p := p)
    (hJ.image_map ι) hu hs' h0' hne
  have hid : IsSeparableHom p (RingHom.id K) := isSeparableHom_of_surjective p fun x => ⟨x, rfl⟩
  -- every automorphism of `K` over `κ` fixes the coefficients of `γ'`
  have hfix : ∀ (σ : K ≃ₐ[κ] K) (a l : Fin m) (i : ℕ), σ ((γ' a l).coeff i) = (γ' a l).coeff i := by
    intro σ a l i
    have hσ : (σ : K →+* K).comp ι = ι := RingHom.ext fun x => σ.commutes x
    have hc : Carries (RingHom.id K) (σ : K →+* K) (MvPolynomial.map ι '' J) 1 := by
      rw [carries_image_map_iff, RingHom.id_comp, hσ]
      intro G hG
      rw [linearSubst_one]
      exact hG
    have e := congrFun (congrFun (hγ'.twist_coeff hid Matrix.blockTriangular_one
      (fun _ => by rw [Matrix.one_apply_eq]; exact one_ne_zero) hc i) a) l
    simpa only [Matrix.mul_one, Matrix.one_mul, Matrix.one_apply_eq, div_one, one_pow, one_smul,
      Matrix.map_apply, RingHom.coe_coe, RingHom.id_apply] using e
  obtain ⟨γ, hγ⟩ := exists_map_eq_of_coeff_mem_range ι fun a l i =>
    (InfiniteGalois.mem_range_algebraMap_iff_fixed _).2 fun σ => hfix σ a l i
  have hco : ∀ a l i, (γ' a l).coeff i = ι ((γ a l).coeff i) := fun a l i => by
    rw [← hγ, Matrix.map_apply, coeff_map]
  have hcm : ∀ i, coeffMatrix γ' i = (coeffMatrix γ i).map ι := fun i => by
    rw [← hγ, coeffMatrix_map]
  have hinjM : Function.Injective fun M : Matrix (Fin m) (Fin m) κ => M.map ι :=
    Matrix.map_injective ι.injective
  have hinjP : Function.Injective (Polynomial.map ι) := map_injective ι ι.injective
  refine ⟨γ, a₀, l₀, ⟨⟨?_, fun a => hinjP ?_⟩, ?_, ?_, hinjM ?_, ?_,
    hγ'.pivot_lt, ι.injective ?_, fun a l h hk => ι.injective ?_, ?_⟩⟩
  · intro a l h
    apply hinjP
    rw [← Matrix.map_apply (f := Polynomial.map ι), hγ, hγ'.lowerUnitriangular.1 h,
      Polynomial.map_zero]
  · rw [← Matrix.map_apply (f := Polynomial.map ι), hγ, hγ'.lowerUnitriangular.2 a,
      Polynomial.map_one]
  · refine Stabilizes.of_map (mapRingHom ι) (map_injective ι ι.injective) hJ ?_
    have hC : (mapRingHom ι).comp (C : κ →+* κ[X]) = C.comp ι := RingHom.ext fun x => by simp
    rw [hC, coe_mapRingHom, hγ]
    exact (stabilizes_image_map_iff ι).1 hγ'.stabilizes
  · refine isAdditiveCurve_iff.2 fun i j => hinjM ?_
    beta_reduce
    rw [Matrix.map_mul, Matrix.map_smul' _ _ _ (map_mul ι), map_natCast, ← hcm, ← hcm, ← hcm]
    exact isAdditiveCurve_iff.1 hγ'.additive i j
  · beta_reduce
    rw [← hcm, hγ'.constantCoeff, Matrix.map_one _ (map_zero ι) (map_one ι)]
  · intro h1
    apply hγ'.ne_one
    rw [← hγ, h1, Matrix.map_one _ (Polynomial.map_zero ι) (Polynomial.map_one ι)]
  · rw [← hco, map_one ι]
    exact hγ'.pivot_coeff
  · rw [← hco, map_zero ι]
    exact hγ'.pivot_min a l h hk
  -- the twist, through an extension of `T₂` to the separable closures
  intro E _ T₁ T₂ A h₁ hA hd hc i
  obtain ⟨T₁', hT₁', hT₁ι⟩ := h₁
  set ιE := algebraMap E (SeparableClosure E)
  let _ : Algebra κ (SeparableClosure E) := (ιE.comp T₂).toAlgebra
  set f : K →ₐ[κ] SeparableClosure E := IsSepClosed.lift
  have hT₂ι : ∀ x, (f : K →+* SeparableClosure E) (ι x) = ιE (T₂ x) := fun x => f.commutes x
  have hcK : Carries T₁' (f : K →+* SeparableClosure E) (MvPolynomial.map ι '' J) (A.map ιE) := by
    rw [carries_image_map_iff, show T₁'.comp ι = ιE.comp T₁ from RingHom.ext hT₁ι,
      show (f : K →+* SeparableClosure E).comp ι = ιE.comp T₂ from RingHom.ext hT₂ι]
    exact hc.map ιE
  have hA' : (A.map ιE).IsLowerTriangular := by
    intro a l h
    rw [Matrix.map_apply, hA h, map_zero]
  have hd' : ∀ a, A.map ιE a a ≠ 0 := fun a => by
    rw [Matrix.map_apply]
    exact (map_ne_zero ιE).2 (hd a)
  have e₁ : ∀ (T : κ →+* E) (T' : K →+* SeparableClosure E), (∀ x, T' (ι x) = ιE (T x)) →
      γ'.map (fun g => T' (g.coeff i)) = (γ.map fun g => T (g.coeff i)).map ιE := by
    intro T T' hT
    refine Matrix.ext fun a l => ?_
    rw [Matrix.map_apply, Matrix.map_apply, Matrix.map_apply, hco, hT]
  have key := hγ'.twist_coeff hT₁' hA' hd' hcK i
  rw [e₁ T₂ _ hT₂ι, e₁ T₁ T₁' hT₁ι, Matrix.map_apply, Matrix.map_apply, ← map_div₀, ← map_pow,
    ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_smul' _ _ _ (map_mul ιE)] at key
  exact Matrix.map_injective ιE.injective key

/-- **Canonical curves for an absolute `p`-basis** (step C1-11 of the canonical subgroup). If `u`
is an absolute `p`-basis of `κ`, a set of bounded total degree that is not wound has a canonical
curve over `κ` for the maps sending `u` to an absolute `p`-basis. -/
theorem exists_isCanonicalCurve_of_isAbsolutePBasis {p : ℕ} [Fact p.Prime] [CharP κ p]
    {ι : Type*} [Fintype ι] {u : ι → κ} (hu : IsAbsolutePBasis p u)
    {J : Set (MvPolynomial (Fin m) κ)} (hJ : BoundedTotalDegree J) (hW : ¬ IsWound J) :
    ∃ γ a₀ l₀,
      IsCanonicalCurve (fun E _ T => ∃ _ : ExpChar E p, IsAbsolutePBasis p (T ∘ u)) J γ a₀ l₀ := by
  obtain ⟨γ, a₀, l₀, hγ⟩ := exists_isCanonicalCurve_of_not_isWound (p := p) hJ hW
  refine ⟨γ, a₀, l₀, hγ.mono ?_⟩
  rintro E _ T ⟨_, hTu⟩
  exact exists_isSeparableHom_separableClosure T hu hTu

/-- **Unwound sets have additive curves** (step C1-11 of the canonical subgroup). A set of bounded
total degree over a field of characteristic `p` that is not wound is stabilized by a lower
unitriangular additive curve over `κ` through `1` other than `1`. -/
theorem exists_isAdditiveCurve_of_not_isWound {p : ℕ} [Fact p.Prime] [CharP κ p]
    {J : Set (MvPolynomial (Fin m) κ)} (hJ : BoundedTotalDegree J) (hW : ¬ IsWound J) :
    ∃ δ : Matrix (Fin m) (Fin m) κ[X], IsLowerUnitriangular δ ∧ Stabilizes C J δ ∧
      IsAdditiveCurve δ ∧ δ.map constantCoeff = 1 ∧ δ ≠ 1 := by
  obtain ⟨γ, _, _, hγ⟩ := exists_isCanonicalCurve_of_not_isWound (p := p) hJ hW
  exact ⟨γ, hγ.lowerUnitriangular, hγ.stabilizes, hγ.additive,
    by rw [← coeffMatrix_zero_eq, hγ.constantCoeff], hγ.ne_one⟩

section Named

variable (p : ℕ) [Fact p.Prime] [CharP κ p] {J : Set (MvPolynomial (Fin m) κ)}

/-- **The canonical curve** of a set of bounded total degree that is not wound, a chosen canonical
curve over `κ` for the maps that extend to a separable map of separable closures. -/
noncomputable def canonicalCurve (hJ : BoundedTotalDegree J) (hW : ¬ IsWound J) :
    Matrix (Fin m) (Fin m) κ[X] :=
  (exists_isCanonicalCurve_of_not_isWound (p := p) hJ hW).choose

/-- **The pivot of the canonical curve**, the entry `(a₀, l₀)` below the diagonal whose
coefficient of `t` is `1`. -/
noncomputable def canonicalPivot (hJ : BoundedTotalDegree J) (hW : ¬ IsWound J) :
    Fin m × Fin m :=
  ((exists_isCanonicalCurve_of_not_isWound (p := p) hJ hW).choose_spec.choose,
    (exists_isCanonicalCurve_of_not_isWound (p := p) hJ hW).choose_spec.choose_spec.choose)

/-- The canonical curve is a canonical curve at its pivot for the maps that extend to a separable
map of separable closures. -/
theorem isCanonicalCurve_canonicalCurve (hJ : BoundedTotalDegree J) (hW : ¬ IsWound J) :
    IsCanonicalCurve (SepDesc p) J (canonicalCurve p hJ hW) (canonicalPivot p hJ hW).1
      (canonicalPivot p hJ hW).2 :=
  (exists_isCanonicalCurve_of_not_isWound (p := p) hJ hW).choose_spec.choose_spec.choose_spec

/-- With an absolute `p`-basis `u` of `κ`, the canonical curve is a canonical curve at its pivot
for the maps sending `u` to an absolute `p`-basis. -/
theorem isCanonicalCurve_canonicalCurve_of_isAbsolutePBasis {ι : Type*} [Fintype ι] {u : ι → κ}
    (hu : IsAbsolutePBasis p u) (hJ : BoundedTotalDegree J) (hW : ¬ IsWound J) :
    IsCanonicalCurve (fun E _ T => ∃ _ : ExpChar E p, IsAbsolutePBasis p (T ∘ u)) J
      (canonicalCurve p hJ hW) (canonicalPivot p hJ hW).1 (canonicalPivot p hJ hW).2 := by
  refine (isCanonicalCurve_canonicalCurve p hJ hW).mono ?_
  rintro E _ T ⟨_, hTu⟩
  exact exists_isSeparableHom_separableClosure T hu hTu

end Named

end Wound

end Singularity
