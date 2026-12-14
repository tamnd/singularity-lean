/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Scheme.ProjectiveLine
import Singularity.Surface.Examples.DFourOneIdealECharts

/-!
# The morphism from the projective line to `Ẽ` in Proposition 2.5.2

Handbook: Volume 10, Example 2.5.1 and Proposition 2.5.2(c).

Let `w : W ⟶ Spec A` be the blowup of Proposition 2.5.2, with a chart `s = Spec k[Y, R]` in the
orientation `(x, y)` and a chart `s' = Spec k[Y', R']` in the orientation `(y, x)`. The lines
`R = 0` and `R' = 0`, parametrized by `Y = t` and `Y' = u`, agree on the overlap
(`Singularity.DFourOneIdeal.IsSChart.eLine_comp_eq`), so they glue to a morphism
`eLift : ℙ¹_k ⟶ W`. This file constructs it and proves the facts about it that do not need
properness: each parametrized line is a preimmersion, the point `Y' = 0` of the chart `s'` does
not lie on the chart `s`, and the image of `eLift` lies in the closure of the generic point
`η_Ẽ` of `Ẽ`.

## Main results

* `Singularity.DFourOneIdeal.eLift`: the morphism `ℙ¹_k ⟶ W` glued from the two lines.
* `Singularity.DFourOneIdeal.IsSChart.apply_not_mem_range`: a point of the chart `s'` with
  `Y' = 0` does not lie on the chart `s`.
* `Singularity.DFourOneIdeal.IsSChart.eLine_apply_eq_apply`: if the two parametrized lines meet at
  the points `a` and `b`, then `b` is not the point `u = 0`.
* `Singularity.DFourOneIdeal.range_eLift_subset`: the image of `eLift` lies in the closure of
  `η_Ẽ`.

## Implementation notes

The point `Y' = 0` of the chart `s'` is missed by the chart `s` because `s` sees `x` as a multiple
of `y`. If a point `Q` of `s'` with `Y' ∈ Q` were on the chart `s`, then so would be the whole of
`Spec k[Y', R']_Q`, since the image of the chart `s` is open. Lifting the localization through the
open immersion of `s` gives a ring map `φ : k[Y, R] → k[Y', R']_Q` over `A`. Since `x ↦ sX'·Y'`
and `y ↦ sX'` on `s'`, while `x ↦ sX` and `y ↦ sX·Y` on `s`, this gives
`sX' = sX'·Y'·φ(Y)` in the domain `k[Y', R']_Q`, so `Y'` is a unit there, which contradicts
`Y' ∈ Q`.
-/

open AlgebraicGeometry CategoryTheory Ideal MvPolynomial Singularity.Algebra

universe u

namespace Singularity.DFourOneIdeal

/-! ### The parametrized line `R = 0` -/

section Line

variable {k : Type u} [Field k]

theorem eLine_C (c : k) : eLine k (C c) = Polynomial.C c := by
  simp [eLine]

theorem eLine_X_one : eLine k (X 1) = 0 := by
  simp [eLine]

variable (k) in
/-- The parametrization `k[Y, R] → k[t]` of the line `R = 0` is surjective. -/
theorem eLine_surjective : Function.Surjective (eLine k) := by
  intro p
  refine ⟨Polynomial.aeval (X 0 : MvPolynomial (Fin 2) k) p, ?_⟩
  have e : (eLine k).comp (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) k)).toRingHom =
      RingHom.id _ := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · simp [eLine, MvPolynomial.algebraMap_eq]
    · simp [eLine]
  exact congrArg (fun g : Polynomial k →+* Polynomial k => g p) e

/-- Every point of the line `R = 0` specializes from the point `(R)`. -/
theorem primeE_le_comap_eLine (p : PrimeSpectrum (Polynomial k)) :
    primeE k ≤ PrimeSpectrum.comap (eLine k) p := by
  change span {X 1} ≤ (p.asIdeal).comap (eLine k)
  rw [span_le, Set.singleton_subset_iff, SetLike.mem_coe, mem_comap, eLine_X_one]
  exact zero_mem _

instance isClosedImmersion_spec_map_eLine :
    IsClosedImmersion (Spec.map (CommRingCat.ofHom (eLine k))) :=
  IsClosedImmersion.spec_of_surjective _ (eLine_surjective k)

/-- `sX = -(1 + Y^3) R^2` is not zero. -/
theorem sX_ne_zero : sX k ≠ 0 := fun e => by
  have := congrArg (MvPolynomial.eval ![0, 1]) e
  simp at this

end Line

/-! ### The point `Y' = 0` of the chart `s'` is not on the chart `s` -/

section Separate

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [Algebra k A] {x y z : A}
  {W : Scheme.{u}} {w : W ⟶ Spec (CommRingCat.of A)}
  {js js' : Spec (CommRingCat.of (MvPolynomial (Fin 2) k)) ⟶ W}
  {ψ ψ' : A →+* MvPolynomial (Fin 2) k}

/-- **The point `Y' = 0` of `s'` is not on `s`.** If `js` is a chart `s` in the orientation
`(x, y)` and `js'` a chart `s` in the orientation `(y, x)`, a point `Q` of `Spec k[Y', R']` with
`Y' ∈ Q` is not in the image of `js`. -/
theorem IsSChart.apply_not_mem_range (h : IsSChart w x y z js ψ) (h' : IsSChart w y x z js' ψ')
    {Q : PrimeSpectrum (MvPolynomial (Fin 2) k)} (hQ : X 0 ∈ Q.asIdeal) :
    js' Q ∉ Set.range js := by
  intro hmem
  have := h.isOpenImmersion
  have hQp : Q.asIdeal.IsPrime := Q.isPrime
  let L := Localization.AtPrime Q.asIdeal
  have : IsDomain L :=
    IsLocalization.isDomain_localization (primeCompl_le_nonZeroDivisors Q.asIdeal)
  let ι : MvPolynomial (Fin 2) k →+* L := algebraMap _ L
  let g : Spec (CommRingCat.of L) ⟶ W := Spec.map (CommRingCat.ofHom ι) ≫ js'
  have hg : Set.range g ⊆ Set.range js := by
    rintro _ ⟨p, rfl⟩
    have hle : PrimeSpectrum.comap ι p ≤ Q := by
      intro a ha
      by_contra hna
      exact p.isPrime.ne_top (eq_top_of_isUnit_mem _ ha
        (IsLocalization.map_units L (⟨a, hna⟩ : Q.asIdeal.primeCompl)))
    exact (apply_specializes_apply js' hle).mem_open js.isOpenEmbedding.isOpen_range hmem
  let φ := Spec.preimage (IsOpenImmersion.lift js g hg)
  have hφ : Spec.map φ ≫ js = g := by
    rw [Spec.map_preimage, IsOpenImmersion.lift_fac]
  have hcomp : φ.hom.comp ψ = ι.comp ψ' := by
    have e : Spec.map φ ≫ js ≫ w = Spec.map (CommRingCat.ofHom ι) ≫ js' ≫ w := by
      rw [← Category.assoc, hφ, Category.assoc]
    rw [h.comp_eq, h'.comp_eq, ← Spec.map_comp, ← Spec.map_comp] at e
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective e)
  have hx := congrArg (fun f : A →+* L => f x) hcomp
  have hy := congrArg (fun f : A →+* L => f y) hcomp
  simp only [RingHom.comp_apply, h.map_x, h.map_y, h'.map_x, h'.map_y, map_mul] at hx hy
  have hne : ι (sX k) ≠ 0 := fun e => sX_ne_zero
    (IsLocalization.injective L (primeCompl_le_nonZeroDivisors Q.asIdeal) (e.trans (map_zero ι).symm))
  have hu : ι (X 0) * φ (X 0) = 1 := by
    have e : ι (sX k) * (ι (X 0) * φ (X 0) - 1) = 0 := by
      linear_combination hy - φ (X 0) * hx
    exact sub_eq_zero.1 ((mul_eq_zero.1 e).resolve_left hne)
  exact (IsLocalization.AtPrime.isUnit_to_map_iff L Q.asIdeal (X 0)).1
    (isUnit_iff_exists_inv.2 ⟨_, hu⟩) hQ

/-- **The two parametrized lines meet away from `u = 0`.** If the point `a` of the line `R = 0` of
`s` and the point `b` of the line `R' = 0` of `s'` have the same image in `W`, then `b` is not on
`u = 0`. -/
theorem IsSChart.eLine_apply_eq_apply (h : IsSChart w x y z js ψ) (h' : IsSChart w y x z js' ψ')
    {a b : PrimeSpectrum (Polynomial k)}
    (hab : (Spec.map (CommRingCat.ofHom (eLine k)) ≫ js) a =
      (Spec.map (CommRingCat.ofHom (eLine k)) ≫ js') b) :
    Polynomial.X ∉ b.asIdeal := fun hX =>
  h.apply_not_mem_range h' (Q := PrimeSpectrum.comap (eLine k) b)
    (by rwa [PrimeSpectrum.comap_asIdeal, mem_comap, eLine_X_zero]) ⟨_, hab⟩

/-- The parametrized line `R = 0` of a chart `s` is a preimmersion into `W`. -/
theorem IsSChart.isPreimmersion_eLine (h : IsSChart w x y z js ψ) :
    IsPreimmersion (Spec.map (CommRingCat.ofHom (eLine k)) ≫ js) := by
  have := h.isOpenImmersion
  infer_instance

/-- The parametrized line `R = 0` of a chart `s` lies over `Spec k`: followed by `w` and the
structure map `Spec A ⟶ Spec k`, it is the structure map of `Spec k[t]`. -/
theorem IsSChart.eLine_comp_structure (h : IsSChart w x y z js ψ) :
    Spec.map (CommRingCat.ofHom (eLine k)) ≫ js ≫ w ≫
        Spec.map (CommRingCat.ofHom (algebraMap k A)) =
      Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k))) := by
  rw [reassoc_of% h.comp_eq, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    ← CommRingCat.ofHom_comp]
  congr 2
  ext c
  simp [h.map_algebraMap, eLine_C]

end Separate

/-! ### The morphism `ℙ¹_k ⟶ W` -/

section Lift

variable {k : Type u} [Field k] {ω : k} {A : Type u} [CommRing A] [Algebra k A] {x y z : A}
  {W : Scheme.{u}} {w : W ⟶ Spec (CommRingCat.of A)}
  {D : (Spec (CommRingCat.of A)).IdealSheafData}
  {js js' : Spec (CommRingCat.of (MvPolynomial (Fin 2) k)) ⟶ W}
  {ψ ψ' : A →+* MvPolynomial (Fin 2) k}

/-- **The morphism `ℙ¹_k ⟶ W` onto `Ẽ`**, glued from the line `R = 0` of the chart `s`,
parametrized by `Y = t`, and the line `R' = 0` of the chart `s'`, parametrized by `Y' = u`. -/
noncomputable def eLift (hw : IsBlowup w D) (hP : IsCubicPresentation k x y z)
    (h : IsSChart w x y z js ψ) (h' : IsSChart w y x z js' ψ') : projectiveLine k ⟶ W :=
  projectiveLineLift (Spec.map (CommRingCat.ofHom (eLine k)) ≫ js)
    (Spec.map (CommRingCat.ofHom (eLine k)) ≫ js') (h.eLine_comp_eq hw hP h')

@[reassoc]
theorem projectiveLineChart_zero_comp_eLift (hw : IsBlowup w D) (hP : IsCubicPresentation k x y z)
    (h : IsSChart w x y z js ψ) (h' : IsSChart w y x z js' ψ') :
    projectiveLineChart k 0 ≫ eLift hw hP h h' = Spec.map (CommRingCat.ofHom (eLine k)) ≫ js :=
  projectiveLineChart_zero_comp_lift _ _ _

@[reassoc]
theorem projectiveLineChart_one_comp_eLift (hw : IsBlowup w D) (hP : IsCubicPresentation k x y z)
    (h : IsSChart w x y z js ψ) (h' : IsSChart w y x z js' ψ') :
    projectiveLineChart k 1 ≫ eLift hw hP h h' = Spec.map (CommRingCat.ofHom (eLine k)) ≫ js' :=
  projectiveLineChart_one_comp_lift _ _ _

/-- **The image of `eLift` lies in the closure of `η_Ẽ`.** -/
theorem range_eLift_subset [IsNoetherianRing A] (hP : IsCubicPresentation k x y z)
    (hf : z ^ 2 + x ^ 3 + y ^ 3 = 0)
    (hw : IsBlowup w (specIdealSheaf (maxIdeal x y z * idealJ x y z)))
    (h : IsSChart w x y z js ψ) (h' : IsSChart w y x z js' ψ') (hω : ω ^ 2 + ω + 1 = 0) :
    Set.range (eLift hw hP h h') ⊆ closure {etaE hP hf hw} := by
  rintro _ ⟨a, rfl⟩
  rw [← specializes_iff_mem_closure]
  have ha : a ∈ (projectiveLineChart k 0).opensRange ⊔ (projectiveLineChart k 1).opensRange := by
    rw [projectiveLineChart_opensRange_sup]
    trivial
  rcases TopologicalSpace.Opens.mem_sup.1 ha with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · have e : eLift hw hP h h' (projectiveLineChart k 0 p) =
        js (PrimeSpectrum.comap (eLine k) p) :=
      congrArg (fun g : Spec (CommRingCat.of (Polynomial k)) ⟶ W => g p)
        (projectiveLineChart_zero_comp_eLift hw hP h h')
    rw [e, ← h.apply_primeE_eq hP hf hw hω]
    exact apply_specializes_apply js (primeE_le_comap_eLine p)
  · have e : eLift hw hP h h' (projectiveLineChart k 1 p) =
        js' (PrimeSpectrum.comap (eLine k) p) :=
      congrArg (fun g : Spec (CommRingCat.of (Polynomial k)) ⟶ W => g p)
        (projectiveLineChart_one_comp_eLift hw hP h h')
    rw [e, ← h'.swap_apply_primeE_eq hP hf hw hω]
    exact apply_specializes_apply js' (primeE_le_comap_eLine p)

end Lift

end Singularity.DFourOneIdeal
