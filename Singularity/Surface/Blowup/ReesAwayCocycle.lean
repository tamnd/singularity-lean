/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Surface.Blowup.ReesAwayOverlap
import Mathlib.Tactic.Ring

/-!
# The overlap isomorphisms of the charts of the blowup satisfy the cocycle condition

Handbook: Volume 4, Section 1.1 (Blowups); Volume 8, Section 2.4 (The extension of the family and the end of the proof).

This file proves the cocycle condition for the overlap isomorphisms of Volume 4, Lemma 1.1.3 of the handbook (the formula `(∗)` after the lemma), in algebraic form. The same algebra gives the gluing data of the four charts of the node in Volume 8, Proposition 2.4.3. Let `A` be a commutative ring, let `I` be an ideal of `A` and let `f, g, h ∈ I`. Let `B_f = A[I/f]` be the chart of `Singularity.idealChart`. The file `Singularity/Surface/Blowup/ReesAwayOverlap.lean` gives the overlap isomorphism `φ_{fg} : (B_f)_{g/f} ≃ (B_g)_{f/g}`. The triple overlap `D₊(f t) ∩ D₊(g t) ∩ D₊(h t)` is `Spec T_f` in the chart of `f`, with `T_f = (B_f)_{(g/f)(h/f)}`. The ring `T_f` is a localization of `(B_f)_{g/f}` and of `(B_f)_{h/f}`. We prove that `φ_{fg}` extends to a unique map `T_f → T_g`, and that these extensions satisfy `ψ_{gh} ∘ ψ_{fg} = ψ_{fh}`. We do not need that `f`, `g` or `h` is a nonzerodivisor.

## Main results

* `Singularity.Algebra.idealChartTripleMapFst` and `Singularity.Algebra.idealChartTripleMapSnd`: the maps `(B_f)_{g/f} → T_f` and `(B_f)_{h/f} → T_f`.
* `Singularity.Algebra.idealChartTripleEquiv`: the ring isomorphism `T_f ≃ S_(y)` for `y = (f t)(g t)(h t)`, from `HomogeneousLocalization.Away.isLocalization_mul` of Mathlib.
* `Singularity.Algebra.idealChartTripleEquiv_mapFst` and `Singularity.Algebra.idealChartTripleEquiv_mapSnd`: on `(B_f)_{g/f}` this isomorphism is the isomorphism `(B_f)_{g/f} ≃ S_(x)` of `Singularity/Surface/Blowup/ReesAwayOverlap.lean`, followed by the map `S_(x) → S_(y)`.
* `Singularity.Algebra.idealChartTripleEquiv_overlap₁` and the two others: the overlap isomorphisms commute with the isomorphisms to `S_(y)`.
* `Singularity.Algebra.idealChartOverlapEquiv_cocycle`: **the cocycle condition**. If `ψ₁ : T_f → T_g`, `ψ₂ : T_g → T_h` and `ψ₃ : T_f → T_h` are ring maps that extend `φ_{fg}`, `φ_{gh}` and `φ_{fh}`, then `ψ₂ ∘ ψ₁ = ψ₃`.
* `Singularity.Algebra.exists_idealChartOverlapEquiv_cocycle`: such extensions exist, they are ring isomorphisms, and `ψ₁` followed by `ψ₂` is `ψ₃`.

## The proof

Let `S = ⊕ I^n t^n` be the Rees algebra and let `y = (f t)(g t)(h t)`. Mathlib proves that `S_(y)` is the localization of `S_(f t)` at `((g t)(h t))/(f t)^2`. The isomorphism `S_(f t) ≃ A[I/f]` sends this element to `(g/f)(h/f)`. So `T_f` is isomorphic to `S_(y)`. On the image of `B_f` this isomorphism is the map `S_(f t) → S_(y)`. The map `S_(f t) → S_(y)` is the composite `S_(f t) → S_((f t)(g t)) → S_(y)`. So the isomorphism `T_f ≃ S_(y)` extends the isomorphism `(B_f)_{g/f} ≃ S_((f t)(g t))` that defines `φ_{fg}`. Thus each overlap isomorphism commutes with the isomorphisms to `S_(y)`. A ring map out of `T_f` is determined by its values on `B_f`, because `T_f` is a localization of `B_f`. So each extension `ψ` is the composite of the isomorphisms to `S_(y)`, and the cocycle condition follows.

## What is not proved

We do not construct `Proj S` or the blowup as a scheme. So we do not prove that the triple overlap of the open sets `D₊(f t)` is `Spec T_f`, and we do not glue the charts into a scheme. The cocycle condition is the condition on the rings. The gluing of the schemes `Spec B_f` along these data is not proved.

## References

* [Har77] R. Hartshorne, Algebraic Geometry, Graduate Texts in Mathematics 52, Springer, 1977, II.2.5, II.2.12 (Exercise) and II.7.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

namespace Singularity.Algebra

open Polynomial

variable {A : Type*} [CommRing A] {I : Ideal A} {f g h : A}

/-! ### The map `S_(p) → S_(p q) → S_(p q r)` -/

theorem reesDegOne_mul_mem (hg : g ∈ I) (hh : h ∈ I) :
    reesDegOne hg * reesDegOne hh ∈ reesGrade I (1 + 1) :=
  SetLike.mul_mem_graded (reesDegOne_mem hg) (reesDegOne_mem hh)

/-- The map `S_(p) → S_(p q)` followed by the map `S_(p q) → S_(p q r)` is the map `S_(p) → S_(p w)` for `w = q r`. -/
theorem awayMap_reesGrade_awayMap {p q r w x y : reesAlgebra I} {d e e' e'' : ℕ}
    (hp : p ∈ reesGrade I d) (hq : q ∈ reesGrade I e) (hr : r ∈ reesGrade I e')
    (hw : w ∈ reesGrade I e'') (hqr : q * r = w) (hx : x = p * q) (hxy : y = x * r)
    (hy : y = p * w) (z : HomogeneousLocalization.Away (reesGrade I) p) :
    HomogeneousLocalization.awayMap (reesGrade I) hr hxy
        (HomogeneousLocalization.awayMap (reesGrade I) hq hx z) =
      HomogeneousLocalization.awayMap (reesGrade I) hw hy z := by
  subst hqr
  obtain ⟨n, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective (reesGrade I) hp z
  simp only [HomogeneousLocalization.awayMap_mk]
  apply HomogeneousLocalization.val_injective
  simp only [HomogeneousLocalization.Away.val_mk, mul_pow, mul_assoc]

/-- The isomorphism `(A[I/f])_{g/f} ≃ S_(x)` sends the image of `b ∈ A[I/f]` to the image of `b` under `A[I/f] ≃ S_(f t) → S_(x)`. -/
theorem idealChartAwayMulEquiv_algebraMap_idealChart (hf : f ∈ I) (hg : g ∈ I)
    {x : reesAlgebra I} (hx : x = reesDegOne hf * reesDegOne hg) (b : idealChart I f) :
    idealChartAwayMulEquiv hf hg hx
        (algebraMap (idealChart I f) (Localization.Away (idealChartDiv hg f)) b) =
      HomogeneousLocalization.awayMap (reesGrade I) (reesDegOne_mem hg) hx
        ((reesAwayEquivIdealChart hf).symm b) := by
  let := (HomogeneousLocalization.awayMap (reesGrade I) (reesDegOne_mem hg) hx).toAlgebra
  have := HomogeneousLocalization.Away.isLocalization_mul (reesDegOne_mem hf)
    (reesDegOne_mem hg) hx one_ne_zero
  rw [idealChartAwayMulEquiv, IsLocalization.ringEquivOfRingEquiv_eq,
    RingHom.algebraMap_toAlgebra]

/-! ### The triple overlap -/

/-- The isomorphism `S_(f t) ≃ A[I/f]` sends `((g t)(h t))/(f t)^2` to `(g/f)(h/f)`. -/
theorem reesAwayEquivIdealChart_isLocalizationElem_mul (hf : f ∈ I) (hg : g ∈ I)
    (hh : h ∈ I) :
    reesAwayEquivIdealChart hf (HomogeneousLocalization.Away.isLocalizationElem
      (reesDegOne_mem hf) (reesDegOne_mul_mem hg hh)) =
        idealChartDiv hg f * idealChartDiv hh f := by
  apply Subtype.ext
  refine (reesAwayEquivIdealChart_mk_of_eq hf (1 + 1) ((reesDegOne hg * reesDegOne hh) ^ 1) _
    (g * h) ?_).trans ?_
  · simp only [smul_eq_mul, Nat.nsmul_eq_mul, mul_one, pow_one, Subalgebra.coe_mul,
      coe_reesDegOne, monomial_mul_monomial]
  · simp only [smul_eq_mul, Nat.nsmul_eq_mul, mul_one, Subalgebra.coe_mul, coe_idealChartDiv,
      map_mul]
    ring

/-- The map from the overlap `(A[I/f])_{g/f}` to the triple overlap `(A[I/f])_{(g/f)(h/f)}`. -/
noncomputable def idealChartTripleMapFst (hg : g ∈ I) (hh : h ∈ I) (f : A) :
    Localization.Away (idealChartDiv hg f) →+*
      Localization.Away (idealChartDiv hg f * idealChartDiv hh f) :=
  IsLocalization.Away.awayToAwayRight (idealChartDiv hg f) (idealChartDiv hh f)

/-- The map from the overlap `(A[I/f])_{h/f}` to the triple overlap `(A[I/f])_{(g/f)(h/f)}`. -/
noncomputable def idealChartTripleMapSnd (hg : g ∈ I) (hh : h ∈ I) (f : A) :
    Localization.Away (idealChartDiv hh f) →+*
      Localization.Away (idealChartDiv hg f * idealChartDiv hh f) :=
  IsLocalization.Away.awayToAwayLeft (idealChartDiv hh f) (idealChartDiv hg f)

theorem idealChartTripleMapFst_algebraMap (hg : g ∈ I) (hh : h ∈ I) (f : A)
    (b : idealChart I f) :
    idealChartTripleMapFst hg hh f
        (algebraMap (idealChart I f) (Localization.Away (idealChartDiv hg f)) b) =
      algebraMap (idealChart I f) (Localization.Away (idealChartDiv hg f * idealChartDiv hh f))
        b :=
  IsLocalization.Away.awayToAwayRight_eq (S := Localization.Away (idealChartDiv hg f))
    (P := Localization.Away (idealChartDiv hg f * idealChartDiv hh f)) (idealChartDiv hg f)
    (idealChartDiv hh f) b

theorem idealChartTripleMapSnd_algebraMap (hg : g ∈ I) (hh : h ∈ I) (f : A)
    (b : idealChart I f) :
    idealChartTripleMapSnd hg hh f
        (algebraMap (idealChart I f) (Localization.Away (idealChartDiv hh f)) b) =
      algebraMap (idealChart I f) (Localization.Away (idealChartDiv hg f * idealChartDiv hh f))
        b :=
  IsLocalization.Away.awayToAwayLeft_eq (S := Localization.Away (idealChartDiv hh f))
    (P := Localization.Away (idealChartDiv hg f * idealChartDiv hh f)) (idealChartDiv hh f)
    (idealChartDiv hg f) b

/-- Two ring maps out of the triple overlap `(A[I/f])_{(g/f)(h/f)}` that agree on the overlap `(A[I/f])_{g/f}` are equal. -/
theorem idealChartTripleMapFst_ringHom_ext {Q : Type*} [Semiring Q] (hg : g ∈ I) (hh : h ∈ I)
    (f : A) {χ₁ χ₂ : Localization.Away (idealChartDiv hg f * idealChartDiv hh f) →+* Q}
    (hχ : ∀ z, χ₁ (idealChartTripleMapFst hg hh f z) = χ₂ (idealChartTripleMapFst hg hh f z)) :
    χ₁ = χ₂ :=
  IsLocalization.ringHom_ext (Submonoid.powers (idealChartDiv hg f * idealChartDiv hh f))
    (RingHom.ext fun b => by
      have hb := hχ (algebraMap (idealChart I f) (Localization.Away (idealChartDiv hg f)) b)
      rw [idealChartTripleMapFst_algebraMap] at hb
      exact hb)

/-- Two ring maps out of the triple overlap `(A[I/f])_{(g/f)(h/f)}` that agree on the overlap `(A[I/f])_{h/f}` are equal. -/
theorem idealChartTripleMapSnd_ringHom_ext {Q : Type*} [Semiring Q] (hg : g ∈ I) (hh : h ∈ I)
    (f : A) {χ₁ χ₂ : Localization.Away (idealChartDiv hg f * idealChartDiv hh f) →+* Q}
    (hχ : ∀ z, χ₁ (idealChartTripleMapSnd hg hh f z) = χ₂ (idealChartTripleMapSnd hg hh f z)) :
    χ₁ = χ₂ :=
  IsLocalization.ringHom_ext (Submonoid.powers (idealChartDiv hg f * idealChartDiv hh f))
    (RingHom.ext fun b => by
      have hb := hχ (algebraMap (idealChart I f) (Localization.Away (idealChartDiv hh f)) b)
      rw [idealChartTripleMapSnd_algebraMap] at hb
      exact hb)

/-- Let `y = (f t)(g t)(h t)`. The triple overlap `(A[I/f])_{(g/f)(h/f)}` is isomorphic to the degree 0 part `S_(y)`. The proof uses `HomogeneousLocalization.Away.isLocalization_mul` of Mathlib: `S_(y)` is the localization of `S_(f t)` at `((g t)(h t))/(f t)^2`. -/
noncomputable def idealChartTripleEquiv (hf : f ∈ I) (hg : g ∈ I) (hh : h ∈ I)
    {y : reesAlgebra I} (hy : y = reesDegOne hf * (reesDegOne hg * reesDegOne hh)) :
    Localization.Away (idealChartDiv hg f * idealChartDiv hh f) ≃+*
      HomogeneousLocalization.Away (reesGrade I) y :=
  letI := (HomogeneousLocalization.awayMap (reesGrade I) (reesDegOne_mul_mem hg hh) hy).toAlgebra
  haveI := HomogeneousLocalization.Away.isLocalization_mul (reesDegOne_mem hf)
    (reesDegOne_mul_mem hg hh) hy one_ne_zero
  IsLocalization.ringEquivOfRingEquiv
    (M := Submonoid.powers (idealChartDiv hg f * idealChartDiv hh f))
    (T := Submonoid.powers (HomogeneousLocalization.Away.isLocalizationElem
      (reesDegOne_mem hf) (reesDegOne_mul_mem hg hh)))
    (Localization.Away (idealChartDiv hg f * idealChartDiv hh f))
    (HomogeneousLocalization.Away (reesGrade I) y)
    (reesAwayEquivIdealChart hf).symm (by
      rw [Submonoid.map_powers]
      congr 1
      exact (RingEquiv.symm_apply_eq _).mpr
        (reesAwayEquivIdealChart_isLocalizationElem_mul hf hg hh).symm)

/-- The isomorphism `T_f ≃ S_(y)` sends the image of `b ∈ A[I/f]` to the image of `b` under `A[I/f] ≃ S_(f t) → S_(y)`. -/
theorem idealChartTripleEquiv_algebraMap (hf : f ∈ I) (hg : g ∈ I) (hh : h ∈ I)
    {y : reesAlgebra I} (hy : y = reesDegOne hf * (reesDegOne hg * reesDegOne hh))
    (b : idealChart I f) :
    idealChartTripleEquiv hf hg hh hy
        (algebraMap (idealChart I f) (Localization.Away (idealChartDiv hg f * idealChartDiv hh f))
          b) =
      HomogeneousLocalization.awayMap (reesGrade I) (reesDegOne_mul_mem hg hh) hy
        ((reesAwayEquivIdealChart hf).symm b) := by
  let := (HomogeneousLocalization.awayMap (reesGrade I) (reesDegOne_mul_mem hg hh) hy).toAlgebra
  have := HomogeneousLocalization.Away.isLocalization_mul (reesDegOne_mem hf)
    (reesDegOne_mul_mem hg hh) hy one_ne_zero
  rw [idealChartTripleEquiv, IsLocalization.ringEquivOfRingEquiv_eq,
    RingHom.algebraMap_toAlgebra]

/-- On the overlap `(A[I/f])_{g/f}`, the isomorphism `T_f ≃ S_(y)` is the isomorphism `(A[I/f])_{g/f} ≃ S_(x)` for `x = (f t)(g t)`, followed by the map `S_(x) → S_(y)`. -/
theorem idealChartTripleEquiv_mapFst (hf : f ∈ I) (hg : g ∈ I) (hh : h ∈ I)
    {x y : reesAlgebra I} (hx : x = reesDegOne hf * reesDegOne hg)
    (hxy : y = x * reesDegOne hh) (hy : y = reesDegOne hf * (reesDegOne hg * reesDegOne hh))
    (z : Localization.Away (idealChartDiv hg f)) :
    idealChartTripleEquiv hf hg hh hy (idealChartTripleMapFst hg hh f z) =
      HomogeneousLocalization.awayMap (reesGrade I) (reesDegOne_mem hh) hxy
        (idealChartAwayMulEquiv hf hg hx z) := by
  have key : (idealChartTripleEquiv hf hg hh hy).toRingHom.comp
      (idealChartTripleMapFst hg hh f) =
        (HomogeneousLocalization.awayMap (reesGrade I) (reesDegOne_mem hh) hxy).comp
          (idealChartAwayMulEquiv hf hg hx).toRingHom := by
    refine IsLocalization.ringHom_ext (Submonoid.powers (idealChartDiv hg f))
      (RingHom.ext fun b => ?_)
    simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom]
    rw [idealChartTripleMapFst_algebraMap, idealChartTripleEquiv_algebraMap,
      idealChartAwayMulEquiv_algebraMap_idealChart,
      awayMap_reesGrade_awayMap (reesDegOne_mem hf) (reesDegOne_mem hg) (reesDegOne_mem hh)
        (reesDegOne_mul_mem hg hh) rfl hx hxy hy]
  exact RingHom.congr_fun key z

/-- On the overlap `(A[I/f])_{h/f}`, the isomorphism `T_f ≃ S_(y)` is the isomorphism `(A[I/f])_{h/f} ≃ S_(x)` for `x = (f t)(h t)`, followed by the map `S_(x) → S_(y)`. -/
theorem idealChartTripleEquiv_mapSnd (hf : f ∈ I) (hg : g ∈ I) (hh : h ∈ I)
    {x y : reesAlgebra I} (hx : x = reesDegOne hf * reesDegOne hh)
    (hxy : y = x * reesDegOne hg) (hy : y = reesDegOne hf * (reesDegOne hg * reesDegOne hh))
    (z : Localization.Away (idealChartDiv hh f)) :
    idealChartTripleEquiv hf hg hh hy (idealChartTripleMapSnd hg hh f z) =
      HomogeneousLocalization.awayMap (reesGrade I) (reesDegOne_mem hg) hxy
        (idealChartAwayMulEquiv hf hh hx z) := by
  have key : (idealChartTripleEquiv hf hg hh hy).toRingHom.comp
      (idealChartTripleMapSnd hg hh f) =
        (HomogeneousLocalization.awayMap (reesGrade I) (reesDegOne_mem hg) hxy).comp
          (idealChartAwayMulEquiv hf hh hx).toRingHom := by
    refine IsLocalization.ringHom_ext (Submonoid.powers (idealChartDiv hh f))
      (RingHom.ext fun b => ?_)
    simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom]
    rw [idealChartTripleMapSnd_algebraMap, idealChartTripleEquiv_algebraMap,
      idealChartAwayMulEquiv_algebraMap_idealChart,
      awayMap_reesGrade_awayMap (reesDegOne_mem hf) (reesDegOne_mem hh) (reesDegOne_mem hg)
        (reesDegOne_mul_mem hg hh) (mul_comm (reesDegOne hh) (reesDegOne hg)) hx hxy hy]
  exact RingHom.congr_fun key z

/-! ### The overlap isomorphisms and the isomorphisms to `S_(y)` -/

/-- The overlap isomorphism `φ_{fg}` commutes with the isomorphisms `T_f ≃ S_(y)` and `T_g ≃ S_(y)`. -/
theorem idealChartTripleEquiv_overlap₁ (hf : f ∈ I) (hg : g ∈ I) (hh : h ∈ I)
    {y : reesAlgebra I} (hyf : y = reesDegOne hf * (reesDegOne hg * reesDegOne hh))
    (hyg : y = reesDegOne hg * (reesDegOne hf * reesDegOne hh))
    (hxy : y = reesDegOne hf * reesDegOne hg * reesDegOne hh)
    (z : Localization.Away (idealChartDiv hg f)) :
    idealChartTripleEquiv hg hf hh hyg
        (idealChartTripleMapFst hf hh g (idealChartOverlapEquiv hf hg z)) =
      idealChartTripleEquiv hf hg hh hyf (idealChartTripleMapFst hg hh f z) := by
  rw [idealChartTripleEquiv_mapFst hg hf hh (mul_comm (reesDegOne hf) (reesDegOne hg)) hxy hyg,
    idealChartTripleEquiv_mapFst hf hg hh rfl hxy hyf, idealChartOverlapEquiv,
    RingEquiv.trans_apply, RingEquiv.apply_symm_apply]

/-- The overlap isomorphism `φ_{gh}` commutes with the isomorphisms `T_g ≃ S_(y)` and `T_h ≃ S_(y)`. -/
theorem idealChartTripleEquiv_overlap₂ (hf : f ∈ I) (hg : g ∈ I) (hh : h ∈ I)
    {y : reesAlgebra I} (hyg : y = reesDegOne hg * (reesDegOne hf * reesDegOne hh))
    (hyh : y = reesDegOne hh * (reesDegOne hf * reesDegOne hg))
    (hxy : y = reesDegOne hg * reesDegOne hh * reesDegOne hf)
    (z : Localization.Away (idealChartDiv hh g)) :
    idealChartTripleEquiv hh hf hg hyh
        (idealChartTripleMapSnd hf hg h (idealChartOverlapEquiv hg hh z)) =
      idealChartTripleEquiv hg hf hh hyg (idealChartTripleMapSnd hf hh g z) := by
  rw [idealChartTripleEquiv_mapSnd hh hf hg (mul_comm (reesDegOne hg) (reesDegOne hh)) hxy hyh,
    idealChartTripleEquiv_mapSnd hg hf hh rfl hxy hyg, idealChartOverlapEquiv,
    RingEquiv.trans_apply, RingEquiv.apply_symm_apply]

/-- The overlap isomorphism `φ_{fh}` commutes with the isomorphisms `T_f ≃ S_(y)` and `T_h ≃ S_(y)`. -/
theorem idealChartTripleEquiv_overlap₃ (hf : f ∈ I) (hg : g ∈ I) (hh : h ∈ I)
    {y : reesAlgebra I} (hyf : y = reesDegOne hf * (reesDegOne hg * reesDegOne hh))
    (hyh : y = reesDegOne hh * (reesDegOne hf * reesDegOne hg))
    (hxy : y = reesDegOne hf * reesDegOne hh * reesDegOne hg)
    (z : Localization.Away (idealChartDiv hh f)) :
    idealChartTripleEquiv hh hf hg hyh
        (idealChartTripleMapFst hf hg h (idealChartOverlapEquiv hf hh z)) =
      idealChartTripleEquiv hf hg hh hyf (idealChartTripleMapSnd hg hh f z) := by
  rw [idealChartTripleEquiv_mapFst hh hf hg (mul_comm (reesDegOne hf) (reesDegOne hh)) hxy hyh,
    idealChartTripleEquiv_mapSnd hf hg hh rfl hxy hyf, idealChartOverlapEquiv,
    RingEquiv.trans_apply, RingEquiv.apply_symm_apply]

/-! ### A general fact on ring isomorphisms -/

/-- Let `E : T ≃+* S` and `E' : T' ≃+* S` be ring isomorphisms, let `ψ : T → T'` be a ring map and let `j : B → T` be a ring map such that two ring maps `T → T'` that agree on the image of `j` are equal. If `E' ∘ ψ` and `E` agree on the image of `j`, then `E' ∘ ψ = E`. -/
theorem ringEquiv_apply_eq_of_ringHom_ext {B T T' S : Type*} [CommRing B] [CommRing T]
    [CommRing T'] [Mul S] [Add S] (E : T ≃+* S) (E' : T' ≃+* S) (ψ : T →+* T')
    (j : B →+* T) (hj : ∀ χ₁ χ₂ : T →+* T', (∀ z, χ₁ (j z) = χ₂ (j z)) → χ₁ = χ₂)
    (hψ : ∀ z, E' (ψ (j z)) = E (j z)) (w : T) : E' (ψ w) = E w := by
  have key : ψ = (E.trans E'.symm).toRingHom := by
    apply hj
    intro z
    simp only [RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, RingEquiv.trans_apply]
    rw [← hψ z, RingEquiv.symm_apply_apply]
  rw [key]
  simp only [RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, RingEquiv.trans_apply]
  rw [RingEquiv.apply_symm_apply]

/-! ### The cocycle condition -/

/-- The cocycle condition with the element `y = (f t)(g t)(h t)` of `S` as a variable. This is the form in which `idealChartOverlapEquiv_cocycle` is proved. -/
theorem idealChartOverlapEquiv_cocycle_of_eq (hf : f ∈ I) (hg : g ∈ I) (hh : h ∈ I)
    {y : reesAlgebra I} (hyf : y = reesDegOne hf * (reesDegOne hg * reesDegOne hh))
    (hyg : y = reesDegOne hg * (reesDegOne hf * reesDegOne hh))
    (hyh : y = reesDegOne hh * (reesDegOne hf * reesDegOne hg))
    (hx₁ : y = reesDegOne hf * reesDegOne hg * reesDegOne hh)
    (hx₂ : y = reesDegOne hg * reesDegOne hh * reesDegOne hf)
    (hx₃ : y = reesDegOne hf * reesDegOne hh * reesDegOne hg)
    (ψ₁ : Localization.Away (idealChartDiv hg f * idealChartDiv hh f) →+*
      Localization.Away (idealChartDiv hf g * idealChartDiv hh g))
    (ψ₂ : Localization.Away (idealChartDiv hf g * idealChartDiv hh g) →+*
      Localization.Away (idealChartDiv hf h * idealChartDiv hg h))
    (ψ₃ : Localization.Away (idealChartDiv hg f * idealChartDiv hh f) →+*
      Localization.Away (idealChartDiv hf h * idealChartDiv hg h))
    (h₁ : ∀ z, ψ₁ (idealChartTripleMapFst hg hh f z) =
      idealChartTripleMapFst hf hh g (idealChartOverlapEquiv hf hg z))
    (h₂ : ∀ z, ψ₂ (idealChartTripleMapSnd hf hh g z) =
      idealChartTripleMapSnd hf hg h (idealChartOverlapEquiv hg hh z))
    (h₃ : ∀ z, ψ₃ (idealChartTripleMapSnd hg hh f z) =
      idealChartTripleMapFst hf hg h (idealChartOverlapEquiv hf hh z)) :
    ψ₂.comp ψ₁ = ψ₃ := by
  have p₁ := ringEquiv_apply_eq_of_ringHom_ext
    (B := Localization.Away (idealChartDiv hg f))
    (T := Localization.Away (idealChartDiv hg f * idealChartDiv hh f))
    (T' := Localization.Away (idealChartDiv hf g * idealChartDiv hh g))
    (S := HomogeneousLocalization.Away (reesGrade I) y)
    (idealChartTripleEquiv hf hg hh hyf) (idealChartTripleEquiv hg hf hh hyg) ψ₁
    (idealChartTripleMapFst hg hh f)
    (by
      intro χ₁ χ₂ hχ
      exact idealChartTripleMapFst_ringHom_ext
        (Q := Localization.Away (idealChartDiv hf g * idealChartDiv hh g)) hg hh f hχ)
    (by
      intro z
      exact (congrArg (fun t => idealChartTripleEquiv hg hf hh hyg t) (h₁ z)).trans
        (idealChartTripleEquiv_overlap₁ hf hg hh hyf hyg hx₁ z))
  have p₂ := ringEquiv_apply_eq_of_ringHom_ext
    (B := Localization.Away (idealChartDiv hh g))
    (T := Localization.Away (idealChartDiv hf g * idealChartDiv hh g))
    (T' := Localization.Away (idealChartDiv hf h * idealChartDiv hg h))
    (S := HomogeneousLocalization.Away (reesGrade I) y)
    (idealChartTripleEquiv hg hf hh hyg) (idealChartTripleEquiv hh hf hg hyh) ψ₂
    (idealChartTripleMapSnd hf hh g)
    (by
      intro χ₁ χ₂ hχ
      exact idealChartTripleMapSnd_ringHom_ext
        (Q := Localization.Away (idealChartDiv hf h * idealChartDiv hg h)) hf hh g hχ)
    (by
      intro z
      exact (congrArg (fun t => idealChartTripleEquiv hh hf hg hyh t) (h₂ z)).trans
        (idealChartTripleEquiv_overlap₂ hf hg hh hyg hyh hx₂ z))
  have p₃ := ringEquiv_apply_eq_of_ringHom_ext
    (B := Localization.Away (idealChartDiv hh f))
    (T := Localization.Away (idealChartDiv hg f * idealChartDiv hh f))
    (T' := Localization.Away (idealChartDiv hf h * idealChartDiv hg h))
    (S := HomogeneousLocalization.Away (reesGrade I) y)
    (idealChartTripleEquiv hf hg hh hyf) (idealChartTripleEquiv hh hf hg hyh) ψ₃
    (idealChartTripleMapSnd hg hh f)
    (by
      intro χ₁ χ₂ hχ
      exact idealChartTripleMapSnd_ringHom_ext
        (Q := Localization.Away (idealChartDiv hf h * idealChartDiv hg h)) hg hh f hχ)
    (by
      intro z
      exact (congrArg (fun t => idealChartTripleEquiv hh hf hg hyh t) (h₃ z)).trans
        (idealChartTripleEquiv_overlap₃ hf hg hh hyf hyh hx₃ z))
  refine RingHom.ext fun w => (idealChartTripleEquiv hh hf hg hyh).injective ?_
  exact (p₂ (ψ₁ w)).trans ((p₁ w).trans (p₃ w).symm)

/-- **The cocycle condition** (Volume 4, Lemma 1.1.3 and the formula `(∗)` after it, in algebraic form). Let `f, g, h ∈ I` and let `T_f = (A[I/f])_{(g/f)(h/f)}`, `T_g = (A[I/g])_{(f/g)(h/g)}` and `T_h = (A[I/h])_{(f/h)(g/h)}` be the three rings of the triple overlap. Let `ψ₁ : T_f → T_g`, `ψ₂ : T_g → T_h` and `ψ₃ : T_f → T_h` be ring maps that extend the overlap isomorphisms `φ_{fg}`, `φ_{gh}` and `φ_{fh}`. Then `ψ₂ ∘ ψ₁ = ψ₃`. -/
theorem idealChartOverlapEquiv_cocycle (hf : f ∈ I) (hg : g ∈ I) (hh : h ∈ I)
    (ψ₁ : Localization.Away (idealChartDiv hg f * idealChartDiv hh f) →+*
      Localization.Away (idealChartDiv hf g * idealChartDiv hh g))
    (ψ₂ : Localization.Away (idealChartDiv hf g * idealChartDiv hh g) →+*
      Localization.Away (idealChartDiv hf h * idealChartDiv hg h))
    (ψ₃ : Localization.Away (idealChartDiv hg f * idealChartDiv hh f) →+*
      Localization.Away (idealChartDiv hf h * idealChartDiv hg h))
    (h₁ : ∀ z, ψ₁ (idealChartTripleMapFst hg hh f z) =
      idealChartTripleMapFst hf hh g (idealChartOverlapEquiv hf hg z))
    (h₂ : ∀ z, ψ₂ (idealChartTripleMapSnd hf hh g z) =
      idealChartTripleMapSnd hf hg h (idealChartOverlapEquiv hg hh z))
    (h₃ : ∀ z, ψ₃ (idealChartTripleMapSnd hg hh f z) =
      idealChartTripleMapFst hf hg h (idealChartOverlapEquiv hf hh z)) :
    ψ₂.comp ψ₁ = ψ₃ := by
  have hyf : reesDegOne hf * reesDegOne hg * reesDegOne hh =
      reesDegOne hf * (reesDegOne hg * reesDegOne hh) :=
    mul_assoc (reesDegOne hf) (reesDegOne hg) (reesDegOne hh)
  have hyg : reesDegOne hf * reesDegOne hg * reesDegOne hh =
      reesDegOne hg * (reesDegOne hf * reesDegOne hh) :=
    (mul_assoc (reesDegOne hf) (reesDegOne hg) (reesDegOne hh)).trans
      (mul_left_comm (reesDegOne hf) (reesDegOne hg) (reesDegOne hh))
  have hyh : reesDegOne hf * reesDegOne hg * reesDegOne hh =
      reesDegOne hh * (reesDegOne hf * reesDegOne hg) :=
    mul_comm (reesDegOne hf * reesDegOne hg) (reesDegOne hh)
  have hx₂ : reesDegOne hf * reesDegOne hg * reesDegOne hh =
      reesDegOne hg * reesDegOne hh * reesDegOne hf :=
    (mul_assoc (reesDegOne hf) (reesDegOne hg) (reesDegOne hh)).trans
      (mul_comm (reesDegOne hf) (reesDegOne hg * reesDegOne hh))
  have hx₃ : reesDegOne hf * reesDegOne hg * reesDegOne hh =
      reesDegOne hf * reesDegOne hh * reesDegOne hg :=
    mul_right_comm (reesDegOne hf) (reesDegOne hg) (reesDegOne hh)
  exact idealChartOverlapEquiv_cocycle_of_eq hf hg hh hyf hyg hyh rfl hx₂ hx₃ ψ₁ ψ₂ ψ₃ h₁ h₂ h₃

/-- **The cocycle condition, existence** (Volume 4, Lemma 1.1.3 and the formula `(∗)` after it, in algebraic form). The overlap isomorphisms `φ_{fg}`, `φ_{gh}` and `φ_{fh}` extend to ring isomorphisms `ψ₁ : T_f ≃ T_g`, `ψ₂ : T_g ≃ T_h` and `ψ₃ : T_f ≃ T_h` of the triple overlaps, and `ψ₁` followed by `ψ₂` is `ψ₃`. By `idealChartOverlapEquiv_cocycle` these extensions are unique. -/
theorem exists_idealChartOverlapEquiv_cocycle (hf : f ∈ I) (hg : g ∈ I) (hh : h ∈ I) :
    ∃ (ψ₁ : Localization.Away (idealChartDiv hg f * idealChartDiv hh f) ≃+*
        Localization.Away (idealChartDiv hf g * idealChartDiv hh g))
      (ψ₂ : Localization.Away (idealChartDiv hf g * idealChartDiv hh g) ≃+*
        Localization.Away (idealChartDiv hf h * idealChartDiv hg h))
      (ψ₃ : Localization.Away (idealChartDiv hg f * idealChartDiv hh f) ≃+*
        Localization.Away (idealChartDiv hf h * idealChartDiv hg h)),
      (∀ z, ψ₁ (idealChartTripleMapFst hg hh f z) =
        idealChartTripleMapFst hf hh g (idealChartOverlapEquiv hf hg z)) ∧
      (∀ z, ψ₂ (idealChartTripleMapSnd hf hh g z) =
        idealChartTripleMapSnd hf hg h (idealChartOverlapEquiv hg hh z)) ∧
      (∀ z, ψ₃ (idealChartTripleMapSnd hg hh f z) =
        idealChartTripleMapFst hf hg h (idealChartOverlapEquiv hf hh z)) ∧
      ψ₁.trans ψ₂ = ψ₃ := by
  have hyf : reesDegOne hf * reesDegOne hg * reesDegOne hh =
      reesDegOne hf * (reesDegOne hg * reesDegOne hh) :=
    mul_assoc (reesDegOne hf) (reesDegOne hg) (reesDegOne hh)
  have hyg : reesDegOne hf * reesDegOne hg * reesDegOne hh =
      reesDegOne hg * (reesDegOne hf * reesDegOne hh) :=
    (mul_assoc (reesDegOne hf) (reesDegOne hg) (reesDegOne hh)).trans
      (mul_left_comm (reesDegOne hf) (reesDegOne hg) (reesDegOne hh))
  have hyh : reesDegOne hf * reesDegOne hg * reesDegOne hh =
      reesDegOne hh * (reesDegOne hf * reesDegOne hg) :=
    mul_comm (reesDegOne hf * reesDegOne hg) (reesDegOne hh)
  have hx₂ : reesDegOne hf * reesDegOne hg * reesDegOne hh =
      reesDegOne hg * reesDegOne hh * reesDegOne hf :=
    (mul_assoc (reesDegOne hf) (reesDegOne hg) (reesDegOne hh)).trans
      (mul_comm (reesDegOne hf) (reesDegOne hg * reesDegOne hh))
  have hx₃ : reesDegOne hf * reesDegOne hg * reesDegOne hh =
      reesDegOne hf * reesDegOne hh * reesDegOne hg :=
    mul_right_comm (reesDegOne hf) (reesDegOne hg) (reesDegOne hh)
  refine ⟨(idealChartTripleEquiv hf hg hh hyf).trans (idealChartTripleEquiv hg hf hh hyg).symm,
    (idealChartTripleEquiv hg hf hh hyg).trans (idealChartTripleEquiv hh hf hg hyh).symm,
    (idealChartTripleEquiv hf hg hh hyf).trans (idealChartTripleEquiv hh hf hg hyh).symm,
    fun z => ?_, fun z => ?_, fun z => ?_, ?_⟩
  · rw [RingEquiv.trans_apply, ← idealChartTripleEquiv_overlap₁ hf hg hh hyf hyg rfl z,
      RingEquiv.symm_apply_apply]
  · rw [RingEquiv.trans_apply, ← idealChartTripleEquiv_overlap₂ hf hg hh hyg hyh hx₂ z,
      RingEquiv.symm_apply_apply]
  · rw [RingEquiv.trans_apply, ← idealChartTripleEquiv_overlap₃ hf hg hh hyf hyh hx₃ z,
      RingEquiv.symm_apply_apply]
  · ext w
    simp only [RingEquiv.trans_apply, RingEquiv.apply_symm_apply]

end Singularity.Algebra
