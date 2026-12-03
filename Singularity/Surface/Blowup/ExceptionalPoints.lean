/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Surface.Blowup.Regular
import Singularity.Surface.Blowup.ReesAwayOverlap
import Mathlib.Tactic.LinearCombination

/-!
# The points of the exceptional curve and the rules of the blowup

Handbook: Volume 4, Section 3.1 (Embedded resolution and history).

This file proves the part of Volume 4, Theorem 3.1.8 of the handbook that is about points: the points of the two charts of the blowup of a point glue to the points of the exceptional curve `E`, and the blowup follows the rules of Steps 3 and 4 of the proof. Let `A` be a commutative ring, let `I` be an ideal of `A`, and let `π : Proj S → Spec A` be the blowup of `Spec A` along `I` (`Singularity.Algebra.blowupScheme`). We work with sets of points of the scheme `Proj S`, through the charts `Spec A[I/x] → Proj S` of `Singularity.Algebra.blowupSchemeChartι`.

## Main results

* `Singularity.Algebra.exceptionalLocus`: the set `E = π⁻¹ V(I)` of points of the blowup. It is closed (`Singularity.Algebra.isClosed_exceptionalLocus`).
* `Singularity.Algebra.blowupSchemeChartι_mem_exceptionalLocus_iff`: a point `P` of the chart `Spec A[I/x]` is in `E` if and only if `x ∈ P`. So `E ∩ D₊(x t)` is the image of `V(x)` (`Singularity.Algebra.exceptionalLocus_inter_blowupSchemeChartOpen`).
* `Singularity.Algebra.exceptionalLocus_eq_iUnion`: if `I = (x_i)`, then `E` is the union of the images of the sets `V(x_i)` of the charts.
* `Singularity.Algebra.strictLocus`: for `a ∈ I`, the closed set `V₊(a t)`, the complement of `D₊(a t)`. A point `P` of the chart `Spec A[I/x]` is in it if and only if `a/x ∈ P` (`Singularity.Algebra.blowupSchemeChartι_mem_strictLocus_iff`).
* `Singularity.Algebra.setOf_mem_blowupSchemeToSpec_eq`: the total transform. The set `π⁻¹ V(a)` is `E ∪ V₊(a t)`, because `a = x · (a/x)` in each chart.
* `Singularity.Algebra.exists_blowupSchemeChartι_eq_iff`, `Singularity.Algebra.algebraMap_mem_iff_of_blowupSchemeChartι_eq` and `Singularity.Algebra.idealChartDiv_mem_iff_of_blowupSchemeChartι_eq`: the gluing of two charts on points. A point `P` of the chart of `y` comes from the chart of `x` if and only if `x/y ∉ P`, and the two charts agree on the conditions `x ∈ P` and `a/x ∈ P`.
* `Singularity.Algebra.exceptionalLocus_eq_union_of_span_pair`: if `I = (u, v)`, then `E` is the image of `V(u)` in the chart of `u`, together with the image of `V(v, u/v)` in the chart of `v`.
* `Singularity.Algebra.exceptionalLocus_inter_strictLocus_subset_blowupSchemeChartOpen`: the rule for one curve. If `I = (u, v)` and `a = c u + d v + q` with `d` a unit and `q ∈ I²`, then the points of `E ∩ V₊(a t)` are in the chart of `u`.
* `Singularity.Algebra.exceptionalLocus_inter_strictLocus_inter_strictLocus`: the rule of Step 4 for two curves. If `I = (u, v)`, `a = c u + d v + q`, `b = c' u + d' v + q'` with `q, q' ∈ I²` and `c d' - d c'` a unit, then `E ∩ V₊(a t) ∩ V₊(b t)` is empty.
* `Singularity.Algebra.mem_exceptionalLocus_maximalIdeal_iff`: for a local ring `R`, a point of the blowup at `𝔪` is in `E` if and only if it lies over the closed point.
* `Singularity.Algebra.isMaximal_span_idealChartDiv`: let `R` be a regular local ring of dimension 2 with `𝔪 = (x, y)`, and let `a = c x + d y + q` with `d` a unit and `q ∈ 𝔪²`. Then `(x, a/x)` is a maximal ideal of the chart `R[𝔪/x]`.
* `Singularity.Algebra.exceptionalLocus_inter_strictLocus_eq_singleton`: in this case `E ∩ V₊(a t)` is one point, and it lies in the chart of `u`. This is the point where the strict transform of the regular curve `V(a)` meets `E`.
* `Singularity.Algebra.exists_exceptionalLocus_eq_union_singleton`: for `dim R = 2` and `𝔪 = (u, v)`, the curve `E` is the image of `V(u)` in the chart of `u`, together with one more point, which is not in that chart.

## The proof

The chart `Spec A[I/x] → Proj S` followed by `π` is `Spec` of the map `A → A[I/x]`. So a point `P` of the chart lies over the prime `P ∩ A`, and it is in `E` if and only if `I A[I/x] ⊆ P`. Since `I A[I/x] = x A[I/x]`, this means `x ∈ P`. The chart meets `D₊(a t)` in the basic open set of `(a t)/(x t)`, and this element is `a/x` in `A[I/x]`. The rules come from the identity `a/x = c + d (y/x) + x (q/x²)` in `A[I/x]`, for `a = c x + d y + q`. For the maximal ideal, `R[𝔪/x]/(x)` is the polynomial ring `κ[T]` with `T = y/x` (`Singularity.Algebra.ker_blowupChartQuotientHom`), and the image of `a/x` is `c + d T`, a polynomial of degree 1.

## What is not proved

We do not prove that `E` is isomorphic to `ℙ¹_κ` as a scheme. Mathlib has no theorem that identifies the closed subscheme of `Proj S` cut out by a homogeneous ideal `J` with `Proj (S / J)`, so the statements of this file are about points. The set `V₊(a t)` is the strict transform of `V(a)` in the sense of the handbook proof, where the strict transform of a regular curve is `V(a/x)` on each chart. We do not prove that it is the closure of `π⁻¹ V(a) \ E`. We do not prove the drop of the contact in Step 3 as a statement on the local rings of the scheme `Proj S`, that the blowup is an isomorphism away from the center as a statement on schemes, or that `D_n` has simple normal crossings as a statement on schemes. We treat only the base `Spec R` of a local ring; the reduction from a surface to its local ring at the center is not in Lean.

## References

* [Har77] R. Hartshorne, Algebraic Geometry, Graduate Texts in Mathematics 52, Springer, 1977, II.7 and V.3.
-/

universe u

open AlgebraicGeometry CategoryTheory IsLocalRing

namespace Singularity.Algebra

/-! ### The exceptional set and the charts -/

section General

variable {A : Type u} [CommRing A] {I : Ideal A} {x y a : A}

variable (I) in
/-- The set `E = π⁻¹ V(I)` of points of the blowup of `Spec A` along `I`: the points whose image in `Spec A` contains `I`. These are the points of the exceptional divisor. -/
def exceptionalLocus : Set (blowupScheme I) :=
  {p | I ≤ PrimeSpectrum.asIdeal (R := A) (blowupSchemeToSpec I p)}

theorem mem_exceptionalLocus (p : blowupScheme I) :
    p ∈ exceptionalLocus I ↔ I ≤ PrimeSpectrum.asIdeal (R := A) (blowupSchemeToSpec I p) :=
  Iff.rfl

variable (I) in
/-- The set `E` is closed: it is the inverse image of the closed set `V(I)` of `Spec A`. -/
theorem isClosed_exceptionalLocus : IsClosed (exceptionalLocus I) :=
  (PrimeSpectrum.isClosed_zeroLocus (I : Set A)).preimage (blowupSchemeToSpec I).continuous

/-- The image of a point `P` of the chart `Spec A[I/x]` in `Spec A` is the prime `P ∩ A`. -/
theorem blowupSchemeToSpec_chartι_apply (hx : x ∈ I) (P : PrimeSpectrum (idealChart I x)) :
    blowupSchemeToSpec I (blowupSchemeChartι hx P) =
      PrimeSpectrum.comap (algebraMap A (idealChart I x)) P := by
  refine (Scheme.Hom.comp_apply (blowupSchemeChartι hx) (blowupSchemeToSpec I) P).symm.trans ?_
  rw [blowupSchemeChartι_toSpec]
  rfl

/-- A point `P` of the chart `Spec A[I/x]` is in `E` if and only if `x ∈ P`. -/
theorem blowupSchemeChartι_mem_exceptionalLocus_iff (hx : x ∈ I)
    (P : PrimeSpectrum (idealChart I x)) :
    blowupSchemeChartι hx P ∈ exceptionalLocus I ↔
      algebraMap A (idealChart I x) x ∈ P.asIdeal := by
  rw [mem_exceptionalLocus, blowupSchemeToSpec_chartι_apply, PrimeSpectrum.comap_asIdeal,
    ← Ideal.map_le_iff_le_comap, map_idealChart_eq_span hx, Ideal.span_singleton_le_iff_mem]

/-- The chart `Spec A[I/x]` maps into the open set `D₊(x t)`. -/
theorem blowupSchemeChartι_mem_blowupSchemeChartOpen (hx : x ∈ I)
    (P : PrimeSpectrum (idealChart I x)) : blowupSchemeChartι hx P ∈ blowupSchemeChartOpen hx := by
  rw [← opensRange_blowupSchemeChartι hx]
  exact ⟨P, rfl⟩

/-- Each point of `D₊(x t)` comes from a point of the chart `Spec A[I/x]`. -/
theorem exists_blowupSchemeChartι_eq_of_mem (hx : x ∈ I) {p : blowupScheme I}
    (hp : p ∈ blowupSchemeChartOpen hx) :
    ∃ P : PrimeSpectrum (idealChart I x), blowupSchemeChartι hx P = p := by
  rw [← opensRange_blowupSchemeChartι hx] at hp
  exact hp

/-- Each point of the blowup lies in one of the open sets `D₊(x t)` with `x ∈ I`. -/
theorem exists_mem_blowupSchemeChartOpen_of_ideal (p : blowupScheme I) :
    ∃ (x : A) (hx : x ∈ I), p ∈ blowupSchemeChartOpen hx := by
  have h : Set.range (fun z : I => (z : A)) = (I : Set A) :=
    Set.ext fun z => ⟨by rintro ⟨w, rfl⟩; exact w.2, fun hz => ⟨⟨z, hz⟩, rfl⟩⟩
  obtain ⟨_, hx, hp⟩ :=
    exists_mem_blowupSchemeChartOpen (fun z : I => (z : A)) (by rw [h, Ideal.span_eq]) p
  exact ⟨_, hx, hp⟩

/-- The part of `E` in the chart of `x` is the image of the closed set `V(x)` of `Spec A[I/x]`. -/
theorem exceptionalLocus_inter_blowupSchemeChartOpen (hx : x ∈ I) :
    exceptionalLocus I ∩ (blowupSchemeChartOpen hx : Set (blowupScheme I)) =
      blowupSchemeChartι hx '' PrimeSpectrum.zeroLocus {algebraMap A (idealChart I x) x} := by
  ext p
  constructor
  · rintro ⟨hpE, hp⟩
    obtain ⟨P, rfl⟩ := exists_blowupSchemeChartι_eq_of_mem hx hp
    exact ⟨P, (PrimeSpectrum.mem_zeroLocus _ _).mpr (Set.singleton_subset_iff.mpr
      ((blowupSchemeChartι_mem_exceptionalLocus_iff hx P).mp hpE)), rfl⟩
  · rintro ⟨P, hP, rfl⟩
    exact ⟨(blowupSchemeChartι_mem_exceptionalLocus_iff hx P).mpr
      (Set.singleton_subset_iff.mp ((PrimeSpectrum.mem_zeroLocus _ _).mp hP)),
      blowupSchemeChartι_mem_blowupSchemeChartOpen hx P⟩

/-- Let `I = (x_i)`. Then `E` is the union over `i` of the images of the closed sets `V(x_i)` of the charts `Spec A[I/x_i]`. -/
theorem exceptionalLocus_eq_iUnion {ι : Type*} (x : ι → A) (hI : Ideal.span (Set.range x) = I) :
    exceptionalLocus I = ⋃ (i) (hx : x i ∈ I),
      blowupSchemeChartι hx '' PrimeSpectrum.zeroLocus {algebraMap A (idealChart I (x i)) (x i)} := by
  ext p
  rw [Set.mem_iUnion₂]
  constructor
  · intro hp
    obtain ⟨i, hx, hpx⟩ := exists_mem_blowupSchemeChartOpen x hI p
    refine ⟨i, hx, ?_⟩
    rw [← exceptionalLocus_inter_blowupSchemeChartOpen hx]
    exact ⟨hp, hpx⟩
  · rintro ⟨i, hx, hp⟩
    rw [← exceptionalLocus_inter_blowupSchemeChartOpen hx] at hp
    exact hp.1

/-- A point `P` of the chart `Spec A[I/x]` is in `D₊(a t)` if and only if `a/x ∉ P`. -/
theorem blowupSchemeChartι_mem_chartOpen_iff (ha : a ∈ I) (hx : x ∈ I)
    (P : PrimeSpectrum (idealChart I x)) :
    blowupSchemeChartι hx P ∈ blowupSchemeChartOpen ha ↔ idealChartDiv ha x ∉ P.asIdeal := by
  have h := Proj.awayι_preimage_basicOpen (reesGrade I) (reesDegOne_mem hx) Nat.one_pos
    (reesDegOne_mem ha) Nat.one_pos
  have hP := SetLike.ext_iff.mp h (Spec.map (reesAwayEquivIdealChart hx).toCommRingCatIso.hom P)
  rw [← reesAwayEquivIdealChart_isLocalizationElem hx ha]
  exact hP.trans (PrimeSpectrum.mem_basicOpen _ _)

variable (I) in
/-- The closed set `V₊(a t)` of the blowup, for `a ∈ I`: the complement of `D₊(a t)`. On the chart `Spec A[I/x]` it is `V(a/x)` (`Singularity.Algebra.blowupSchemeChartι_mem_strictLocus_iff`). For a regular curve `V(a)` through the center, this is the strict transform of `V(a)` in the sense of the proof of Volume 4, Theorem 3.1.8. -/
def strictLocus (ha : a ∈ I) : Set (blowupScheme I) :=
  (blowupSchemeChartOpen ha : Set (blowupScheme I))ᶜ

theorem isClosed_strictLocus (ha : a ∈ I) : IsClosed (strictLocus I ha) :=
  (blowupSchemeChartOpen ha).isOpen.isClosed_compl

/-- A point `P` of the chart `Spec A[I/x]` is in `V₊(a t)` if and only if `a/x ∈ P`. -/
theorem blowupSchemeChartι_mem_strictLocus_iff (ha : a ∈ I) (hx : x ∈ I)
    (P : PrimeSpectrum (idealChart I x)) :
    blowupSchemeChartι hx P ∈ strictLocus I ha ↔ idealChartDiv ha x ∈ P.asIdeal := by
  rw [← not_iff_not, ← blowupSchemeChartι_mem_chartOpen_iff ha hx P]
  exact not_not

/-- In the chart `A[I/x]`, the image of `a ∈ I` is `x · (a/x)`. -/
theorem algebraMap_eq_mul_idealChartDiv (ha : a ∈ I) :
    algebraMap A (idealChart I x) a = algebraMap A (idealChart I x) x * idealChartDiv ha x := by
  apply Subtype.ext
  have hxinv := IsLocalization.Away.mul_invSelf (S := Localization.Away x) x
  change algebraMap A (Localization.Away x) a =
    algebraMap A _ x * (algebraMap A _ a * IsLocalization.Away.invSelf x)
  linear_combination (-algebraMap A (Localization.Away x) a) * hxinv

/-- The total transform on one chart: for `a ∈ I`, a point `P` of the chart `Spec A[I/x]` contains `a` if and only if it is in `E` or in `V₊(a t)`. -/
theorem algebraMap_mem_iff_mem_union (ha : a ∈ I) (hx : x ∈ I)
    (P : PrimeSpectrum (idealChart I x)) :
    algebraMap A (idealChart I x) a ∈ P.asIdeal ↔
      blowupSchemeChartι hx P ∈ exceptionalLocus I ∪ strictLocus I ha := by
  rw [Set.mem_union, blowupSchemeChartι_mem_exceptionalLocus_iff,
    blowupSchemeChartι_mem_strictLocus_iff ha hx, algebraMap_eq_mul_idealChartDiv ha]
  exact P.isPrime.mul_mem_iff_mem_or_mem

/-- The total transform: for `a ∈ I`, the inverse image `π⁻¹ V(a)` of `V(a) ⊆ Spec A` is `E ∪ V₊(a t)`. -/
theorem setOf_mem_blowupSchemeToSpec_eq (ha : a ∈ I) :
    {p : blowupScheme I | a ∈ PrimeSpectrum.asIdeal (R := A) (blowupSchemeToSpec I p)} =
      exceptionalLocus I ∪ strictLocus I ha := by
  ext p
  obtain ⟨x, hx, hp⟩ := exists_mem_blowupSchemeChartOpen_of_ideal p
  obtain ⟨P, rfl⟩ := exists_blowupSchemeChartι_eq_of_mem hx hp
  rw [Set.mem_ofPred_eq, blowupSchemeToSpec_chartι_apply, PrimeSpectrum.comap_asIdeal,
    Ideal.mem_comap]
  exact algebraMap_mem_iff_mem_union ha hx P

/-! ### The gluing of two charts on points -/

/-- The overlap of two charts. A point `P` of the chart `Spec A[I/y]` comes from a point of the chart `Spec A[I/x]` if and only if `x/y ∉ P`. -/
theorem exists_blowupSchemeChartι_eq_iff (hx : x ∈ I) (hy : y ∈ I)
    (P : PrimeSpectrum (idealChart I y)) :
    (∃ P' : PrimeSpectrum (idealChart I x), blowupSchemeChartι hx P' = blowupSchemeChartι hy P) ↔
      idealChartDiv hx y ∉ P.asIdeal := by
  rw [← blowupSchemeChartι_mem_chartOpen_iff hx hy P]
  exact ⟨fun ⟨P', h⟩ => h ▸ blowupSchemeChartι_mem_blowupSchemeChartOpen hx P',
    exists_blowupSchemeChartι_eq_of_mem hx⟩

/-- The two charts agree on `E`. If a point `P` of the chart of `x` and a point `P'` of the chart of `y` give the same point of the blowup, then `x ∈ P` if and only if `y ∈ P'`. -/
theorem algebraMap_mem_iff_of_blowupSchemeChartι_eq (hx : x ∈ I) (hy : y ∈ I)
    {P : PrimeSpectrum (idealChart I x)} {P' : PrimeSpectrum (idealChart I y)}
    (h : blowupSchemeChartι hx P = blowupSchemeChartι hy P') :
    algebraMap A (idealChart I x) x ∈ P.asIdeal ↔ algebraMap A (idealChart I y) y ∈ P'.asIdeal := by
  rw [← blowupSchemeChartι_mem_exceptionalLocus_iff hx P,
    ← blowupSchemeChartι_mem_exceptionalLocus_iff hy P', h]

/-- The two charts agree on `V₊(a t)`. If a point `P` of the chart of `x` and a point `P'` of the chart of `y` give the same point of the blowup, then `a/x ∈ P` if and only if `a/y ∈ P'`. -/
theorem idealChartDiv_mem_iff_of_blowupSchemeChartι_eq (ha : a ∈ I) (hx : x ∈ I) (hy : y ∈ I)
    {P : PrimeSpectrum (idealChart I x)} {P' : PrimeSpectrum (idealChart I y)}
    (h : blowupSchemeChartι hx P = blowupSchemeChartι hy P') :
    idealChartDiv ha x ∈ P.asIdeal ↔ idealChartDiv ha y ∈ P'.asIdeal := by
  rw [← blowupSchemeChartι_mem_strictLocus_iff ha hx P,
    ← blowupSchemeChartι_mem_strictLocus_iff ha hy P', h]

/-- The points of `E ∩ V₊(a t)` in the chart of `x` are the images of the points of `V(x, a/x)`. -/
theorem exceptionalLocus_inter_strictLocus_inter_blowupSchemeChartOpen (ha : a ∈ I) (hx : x ∈ I) :
    exceptionalLocus I ∩ strictLocus I ha ∩ (blowupSchemeChartOpen hx : Set (blowupScheme I)) =
      blowupSchemeChartι hx ''
        PrimeSpectrum.zeroLocus {algebraMap A (idealChart I x) x, idealChartDiv ha x} := by
  ext p
  constructor
  · rintro ⟨⟨hpE, hpa⟩, hp⟩
    obtain ⟨P, rfl⟩ := exists_blowupSchemeChartι_eq_of_mem hx hp
    refine ⟨P, (PrimeSpectrum.mem_zeroLocus _ _).mpr (Set.insert_subset_iff.mpr ⟨?_, ?_⟩), rfl⟩
    · exact (blowupSchemeChartι_mem_exceptionalLocus_iff hx P).mp hpE
    · exact Set.singleton_subset_iff.mpr ((blowupSchemeChartι_mem_strictLocus_iff ha hx P).mp hpa)
  · rintro ⟨P, hP, rfl⟩
    obtain ⟨hPx, hPa⟩ := Set.insert_subset_iff.mp ((PrimeSpectrum.mem_zeroLocus _ _).mp hP)
    exact ⟨⟨(blowupSchemeChartι_mem_exceptionalLocus_iff hx P).mpr hPx,
      (blowupSchemeChartι_mem_strictLocus_iff ha hx P).mpr (Set.singleton_subset_iff.mp hPa)⟩,
      blowupSchemeChartι_mem_blowupSchemeChartOpen hx P⟩

/-! ### Two generators -/

variable {u v : A}

/-- Let `I = (u, v)`. Each point of the blowup outside `D₊(u t)` is in `D₊(v t)`. -/
theorem strictLocus_subset_blowupSchemeChartOpen (huv : Ideal.span {u, v} = I) (hu : u ∈ I)
    (hv : v ∈ I) : strictLocus I hu ⊆ (blowupSchemeChartOpen hv : Set (blowupScheme I)) := by
  intro p hp
  have h : Ideal.span (Set.range ![u, v]) = I := by
    rw [Matrix.range_cons_cons_empty]
    exact huv
  rcases Fin.exists_fin_two.mp (exists_mem_blowupSchemeChartOpen ![u, v] h p) with
    ⟨_, hp0⟩ | ⟨_, hp1⟩
  · exact absurd hp0 hp
  · exact hp1

/-- Let `I = (u, v)`. The points of `E` outside the chart of `u` are the images of the points of `V(v, u/v)` of the chart of `v`. -/
theorem exceptionalLocus_inter_strictLocus_of_span_pair (huv : Ideal.span {u, v} = I) (hu : u ∈ I)
    (hv : v ∈ I) :
    exceptionalLocus I ∩ strictLocus I hu = blowupSchemeChartι hv ''
      PrimeSpectrum.zeroLocus {algebraMap A (idealChart I v) v, idealChartDiv hu v} := by
  rw [← exceptionalLocus_inter_strictLocus_inter_blowupSchemeChartOpen hu hv]
  exact (Set.inter_eq_left.mpr fun p hp =>
    strictLocus_subset_blowupSchemeChartOpen huv hu hv hp.2).symm

/-- Volume 4, Theorem 3.1.8, the gluing on points. Let `I = (u, v)`. Then `E` is the image of `V(u)` in the chart `Spec A[I/u]`, together with the image of `V(v, u/v)` in the chart `Spec A[I/v]`. -/
theorem exceptionalLocus_eq_union_of_span_pair (huv : Ideal.span {u, v} = I) (hu : u ∈ I)
    (hv : v ∈ I) :
    exceptionalLocus I =
      blowupSchemeChartι hu '' PrimeSpectrum.zeroLocus {algebraMap A (idealChart I u) u} ∪
        blowupSchemeChartι hv ''
          PrimeSpectrum.zeroLocus {algebraMap A (idealChart I v) v, idealChartDiv hu v} := by
  rw [← exceptionalLocus_inter_blowupSchemeChartOpen hu,
    ← exceptionalLocus_inter_strictLocus_of_span_pair huv hu hv, ← Set.inter_union_distrib_left,
    strictLocus, Set.union_compl_self, Set.inter_univ]

/-! ### The rules of the blowup -/

variable {b c d c' d' q q' : A}

/-- The element `b/x²` of the chart `A[I/x]`, for `b ∈ I²`. -/
noncomputable def idealChartDivSq (hb : b ∈ I ^ 2) (x : A) : idealChart I x :=
  ⟨algebraMap A (Localization.Away x) b * IsLocalization.Away.invSelf x ^ 2,
    algebraMap_mul_invSelf_pow_mem_idealChart 2 b hb⟩

theorem coe_idealChartDivSq (hb : b ∈ I ^ 2) (x : A) :
    (idealChartDivSq hb x : Localization.Away x) =
      algebraMap A (Localization.Away x) b * IsLocalization.Away.invSelf x ^ 2 :=
  rfl

/-- Let `a = c x + d y + q` with `y ∈ I` and `q ∈ I²`. Then `a/x = c + d (y/x) + x (q/x²)` in the chart `A[I/x]`. -/
theorem idealChartDiv_eq_add (ha : a ∈ I) (hy : y ∈ I) (hq : q ∈ I ^ 2)
    (h : a = c * x + d * y + q) :
    idealChartDiv ha x = algebraMap A (idealChart I x) c +
      algebraMap A (idealChart I x) d * idealChartDiv hy x +
        algebraMap A (idealChart I x) x * idealChartDivSq hq x := by
  apply Subtype.ext
  have hxinv := IsLocalization.Away.mul_invSelf (S := Localization.Away x) x
  have hA : algebraMap A (Localization.Away x) a = algebraMap A _ c * algebraMap A _ x +
      algebraMap A _ d * algebraMap A _ y + algebraMap A _ q := by
    rw [h, map_add, map_add, map_mul, map_mul]
  change algebraMap A (Localization.Away x) a * IsLocalization.Away.invSelf x =
    algebraMap A _ c + algebraMap A _ d * (algebraMap A _ y * IsLocalization.Away.invSelf x) +
      algebraMap A _ x * (algebraMap A _ q * IsLocalization.Away.invSelf x ^ 2)
  linear_combination (algebraMap A (Localization.Away x) c -
    algebraMap A _ q * IsLocalization.Away.invSelf x) * hxinv +
      IsLocalization.Away.invSelf x * hA

/-- Let `a = c x + d y + q` with `y ∈ I` and `q ∈ I²`, and let `P ≠ (1)` be an ideal of the chart `A[I/x]` that contains `x`, `y/x` and `a/x`. Then `c` is not a unit. -/
theorem not_isUnit_of_idealChartDiv_mem (ha : a ∈ I) (hy : y ∈ I) (hq : q ∈ I ^ 2)
    (h : a = c * x + d * y + q) {P : Ideal (idealChart I x)} (hP : P ≠ ⊤)
    (hxP : algebraMap A (idealChart I x) x ∈ P) (hyP : idealChartDiv hy x ∈ P)
    (haP : idealChartDiv ha x ∈ P) : ¬IsUnit c := by
  intro hc
  apply hP
  refine Ideal.eq_top_of_isUnit_mem P ?_ (hc.map (algebraMap A (idealChart I x)))
  have h' : algebraMap A (idealChart I x) c = idealChartDiv ha x -
      algebraMap A (idealChart I x) d * idealChartDiv hy x -
        idealChartDivSq hq x * algebraMap A (idealChart I x) x := by
    rw [idealChartDiv_eq_add ha hy hq h]
    ring
  rw [h']
  exact P.sub_mem (P.sub_mem haP (P.mul_mem_left _ hyP)) (P.mul_mem_left _ hxP)

/-- Let `a = c x + d y + q` and `b = c' x + d' y + q'` with `y ∈ I` and `q, q' ∈ I²`, and let `P ≠ (1)` be an ideal of the chart `A[I/x]` that contains `x`, `a/x` and `b/x`. Then `c d' - d c'` is not a unit. -/
theorem not_isUnit_sub_of_idealChartDiv_mem (ha : a ∈ I) (hb : b ∈ I) (hy : y ∈ I)
    (hq : q ∈ I ^ 2) (hq' : q' ∈ I ^ 2) (h : a = c * x + d * y + q)
    (h' : b = c' * x + d' * y + q') {P : Ideal (idealChart I x)} (hP : P ≠ ⊤)
    (hxP : algebraMap A (idealChart I x) x ∈ P) (haP : idealChartDiv ha x ∈ P)
    (hbP : idealChartDiv hb x ∈ P) : ¬IsUnit (c * d' - d * c') := by
  intro hc
  apply hP
  refine Ideal.eq_top_of_isUnit_mem P ?_ (hc.map (algebraMap A (idealChart I x)))
  have key : algebraMap A (idealChart I x) (c * d' - d * c') =
      algebraMap A (idealChart I x) d' * idealChartDiv ha x -
        algebraMap A (idealChart I x) d * idealChartDiv hb x -
          (algebraMap A (idealChart I x) d' * idealChartDivSq hq x -
            algebraMap A (idealChart I x) d * idealChartDivSq hq' x) *
              algebraMap A (idealChart I x) x := by
    rw [idealChartDiv_eq_add ha hy hq h, idealChartDiv_eq_add hb hy hq' h', map_sub, map_mul,
      map_mul]
    ring
  rw [key]
  exact P.sub_mem (P.sub_mem (P.mul_mem_left _ haP) (P.mul_mem_left _ hbP)) (P.mul_mem_left _ hxP)

/-- The rule for one curve. Let `I = (u, v)` and `a = c u + d v + q` with `d` a unit and `q ∈ I²`. Then each point of `E ∩ V₊(a t)` is in the chart of `u`. -/
theorem exceptionalLocus_inter_strictLocus_subset_blowupSchemeChartOpen
    (huv : Ideal.span {u, v} = I) (hu : u ∈ I) (ha : a ∈ I) (hq : q ∈ I ^ 2) (hd : IsUnit d)
    (h : a = c * u + d * v + q) :
    exceptionalLocus I ∩ strictLocus I ha ⊆ (blowupSchemeChartOpen hu : Set (blowupScheme I)) := by
  have hv : v ∈ I := by
    rw [← huv]
    exact Ideal.subset_span (Set.mem_insert_of_mem u (Set.mem_singleton v))
  rintro p ⟨hpE, hpa⟩
  by_contra hpu
  obtain ⟨P, rfl⟩ := exists_blowupSchemeChartι_eq_of_mem hv
    (strictLocus_subset_blowupSchemeChartOpen huv hu hv hpu)
  exact not_isUnit_of_idealChartDiv_mem ha hu hq (show a = d * v + c * u + q by rw [h]; ring)
    P.isPrime.ne_top ((blowupSchemeChartι_mem_exceptionalLocus_iff hv P).mp hpE)
    ((blowupSchemeChartι_mem_strictLocus_iff hu hv P).mp hpu)
    ((blowupSchemeChartι_mem_strictLocus_iff ha hv P).mp hpa) hd

/-- The rule of Step 4 of the proof of Volume 4, Theorem 3.1.8 for two curves. Let `I = (u, v)`, `a = c u + d v + q` and `b = c' u + d' v + q'` with `q, q' ∈ I²` and `c d' - d c'` a unit. Then the sets `V₊(a t)` and `V₊(b t)` do not meet on `E`. -/
theorem exceptionalLocus_inter_strictLocus_inter_strictLocus (huv : Ideal.span {u, v} = I)
    (hu : u ∈ I) (ha : a ∈ I) (hb : b ∈ I) (hq : q ∈ I ^ 2) (hq' : q' ∈ I ^ 2)
    (h : a = c * u + d * v + q) (h' : b = c' * u + d' * v + q') (hdet : IsUnit (c * d' - d * c')) :
    exceptionalLocus I ∩ strictLocus I ha ∩ strictLocus I hb = ∅ := by
  have hv : v ∈ I := by
    rw [← huv]
    exact Ideal.subset_span (Set.mem_insert_of_mem u (Set.mem_singleton v))
  ext p
  refine ⟨?_, fun hp => hp.elim⟩
  rintro ⟨⟨hpE, hpa⟩, hpb⟩
  exfalso
  by_cases hpu : p ∈ blowupSchemeChartOpen hu
  · obtain ⟨P, rfl⟩ := exists_blowupSchemeChartι_eq_of_mem hu hpu
    exact not_isUnit_sub_of_idealChartDiv_mem ha hb hv hq hq' h h' P.isPrime.ne_top
      ((blowupSchemeChartι_mem_exceptionalLocus_iff hu P).mp hpE)
      ((blowupSchemeChartι_mem_strictLocus_iff ha hu P).mp hpa)
      ((blowupSchemeChartι_mem_strictLocus_iff hb hu P).mp hpb) hdet
  · obtain ⟨P, rfl⟩ := exists_blowupSchemeChartι_eq_of_mem hv
      (strictLocus_subset_blowupSchemeChartOpen huv hu hv hpu)
    refine not_isUnit_sub_of_idealChartDiv_mem ha hb hu hq hq'
      (show a = d * v + c * u + q by rw [h]; ring) (show b = d' * v + c' * u + q' by rw [h']; ring)
      P.isPrime.ne_top ((blowupSchemeChartι_mem_exceptionalLocus_iff hv P).mp hpE)
      ((blowupSchemeChartι_mem_strictLocus_iff ha hv P).mp hpa)
      ((blowupSchemeChartι_mem_strictLocus_iff hb hv P).mp hpb) ?_
    have hneg : d * c' - c * d' = -(c * d' - d * c') := by ring
    rw [hneg]
    exact hdet.neg

end General

/-! ### The blowup of a local ring at its maximal ideal -/

section Local

variable {R : Type u} [CommRing R] [IsLocalRing R]

/-- A prime of a local ring contains `𝔪` if and only if it is the closed point. -/
theorem maximalIdeal_le_asIdeal_iff (P : PrimeSpectrum R) :
    maximalIdeal R ≤ P.asIdeal ↔ P = closedPoint R := by
  constructor
  · intro h
    exact PrimeSpectrum.ext (le_antisymm (IsLocalRing.le_maximalIdeal P.isPrime.ne_top) h)
  · rintro rfl
    exact le_rfl

/-- For the blowup of a local ring at `𝔪`, a point is in `E` if and only if it lies over the closed point. -/
theorem mem_exceptionalLocus_maximalIdeal_iff (p : blowupScheme (maximalIdeal R)) :
    p ∈ exceptionalLocus (maximalIdeal R) ↔
      blowupSchemeToSpec (maximalIdeal R) p = closedPoint R :=
  maximalIdeal_le_asIdeal_iff _

end Local

/-! ### The blowup of a regular local ring of dimension 2 -/

section Regular

variable {R : Type u} [CommRing R] [IsRegularLocalRing R]

/-- If the ideal generated by a set `s` is maximal, then `V(s)` is one point. -/
theorem zeroLocus_eq_singleton_of_isMaximal {B : Type*} [CommRing B] {s : Set B}
    (h : (Ideal.span s).IsMaximal) :
    PrimeSpectrum.zeroLocus s = {(⟨Ideal.span s, h.isPrime⟩ : PrimeSpectrum B)} := by
  ext P
  rw [PrimeSpectrum.mem_zeroLocus, Set.mem_singleton_iff, ← Ideal.span_le]
  constructor
  · intro hP
    exact PrimeSpectrum.ext (h.eq_of_le P.isPrime.ne_top hP).symm
  · rintro rfl
    exact le_rfl

/-- Let `R` be a regular local ring of dimension 2 with `𝔪 = (x, y)`, and let `a = c x + d y + q` with `d` a unit and `q ∈ 𝔪²`. Then the ideal `(x, a/x)` of the chart `R[𝔪/x]` is maximal. In geometric terms, the strict transform `V(a/x)` of the regular curve `V(a)` meets `E` in the chart of `x` at one point. The reason is that `R[𝔪/x]/(x)` is the polynomial ring `κ[T]` with `T = y/x`, and the image of `a/x` is `c + d T`. -/
theorem isMaximal_span_idealChartDiv (hR : ringKrullDim R = 2) {x y a c d q : R}
    (hm : maximalIdeal R = Ideal.span {x, y}) (ha : a ∈ maximalIdeal R)
    (hq : q ∈ maximalIdeal R ^ 2) (hd : IsUnit d) (h : a = c * x + d * y + q) :
    (Ideal.span {algebraMap R (idealChart (maximalIdeal R) x) x, idealChartDiv ha x}).IsMaximal := by
  set J := Ideal.span {algebraMap R (idealChart (maximalIdeal R) x) x, idealChartDiv ha x}
  have hx : x ∈ maximalIdeal R := by
    rw [hm]
    exact Ideal.subset_span (Set.mem_insert x _)
  have hy : y ∈ maximalIdeal R := by
    rw [hm]
    exact Ideal.subset_span (Set.mem_insert_of_mem x (Set.mem_singleton y))
  have hy' : ∀ i, (![y] : Fin 1 → R) i ∈ maximalIdeal R := fun i => by
    rw [Matrix.cons_val_fin_one]
    exact hy
  have hg : maximalIdeal R = Ideal.span (Set.range (Fin.cons x ![y] : Fin (1 + 1) → R)) := by
    rw [hm]
    exact congrArg Ideal.span (Matrix.range_cons_cons_empty x y ![]).symm
  have hd' : ringKrullDim R = ((1 + 1 : ℕ) : WithBot ℕ∞) := by
    rw [hR]
    norm_num
  obtain ⟨φ, hφ⟩ : ∃ φ : MvPolynomial (Fin 1) R →ₐ[R] idealChart (maximalIdeal R) x,
      φ = blowupChartAeval x hy' := ⟨_, rfl⟩
  have hsurj : Function.Surjective φ := by
    rw [hφ]
    exact blowupChartAeval_surjective hg
  have hX : ∀ i, φ (MvPolynomial.X i) = idealChartDiv hy x := fun i => by
    rw [hφ]
    apply Subtype.ext
    refine (coe_blowupChartAeval x hy' (MvPolynomial.X i)).trans ?_
    rw [MvPolynomial.aeval_X, Matrix.cons_val_fin_one, coe_idealChartDiv]
  have hJx : algebraMap R (idealChart (maximalIdeal R) x) x ∈ J :=
    Ideal.subset_span (Set.mem_insert _ _)
  have hJa : idealChartDiv ha x ∈ J :=
    Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  obtain ⟨e, he⟩ := hd.exists_right_inv
  -- The element `y/x` is congruent to `-c e` modulo `J`, where `d e = 1`.
  have hT : idealChartDiv hy x - algebraMap R (idealChart (maximalIdeal R) x) (-(c * e)) ∈ J := by
    have he' : algebraMap R (idealChart (maximalIdeal R) x) d *
        algebraMap R (idealChart (maximalIdeal R) x) e = 1 := by
      rw [← map_mul, he, map_one]
    have key : idealChartDiv hy x - algebraMap R (idealChart (maximalIdeal R) x) (-(c * e)) =
        algebraMap R (idealChart (maximalIdeal R) x) e * idealChartDiv ha x -
          (algebraMap R (idealChart (maximalIdeal R) x) e * idealChartDivSq hq x) *
            algebraMap R (idealChart (maximalIdeal R) x) x := by
      rw [idealChartDiv_eq_add ha hy hq h, map_neg, map_mul]
      linear_combination (-idealChartDiv hy x) * he'
    rw [key]
    exact J.sub_mem (J.mul_mem_left _ hJa) (J.mul_mem_left _ hJx)
  -- Each element of the chart is congruent to an element of `R` modulo `J`.
  have hrep : ∀ F : MvPolynomial (Fin 1) R, ∃ r : R,
      φ F - algebraMap R (idealChart (maximalIdeal R) x) r ∈ J := by
    intro F
    induction F using MvPolynomial.induction_on with
    | C r =>
      refine ⟨r, ?_⟩
      rw [MvPolynomial.algHom_C, sub_self]
      exact J.zero_mem
    | add p p' hp hp' =>
      obtain ⟨r, hr⟩ := hp
      obtain ⟨r', hr'⟩ := hp'
      refine ⟨r + r', ?_⟩
      rw [map_add, map_add, add_sub_add_comm]
      exact J.add_mem hr hr'
    | mul_X p i hp =>
      obtain ⟨r, hr⟩ := hp
      refine ⟨r * -(c * e), ?_⟩
      rw [map_mul, hX i, map_mul]
      have hsplit : φ p * idealChartDiv hy x - algebraMap R (idealChart (maximalIdeal R) x) r *
          algebraMap R (idealChart (maximalIdeal R) x) (-(c * e)) =
          (φ p - algebraMap R (idealChart (maximalIdeal R) x) r) * idealChartDiv hy x +
            algebraMap R (idealChart (maximalIdeal R) x) r *
              (idealChartDiv hy x - algebraMap R (idealChart (maximalIdeal R) x) (-(c * e))) := by
        ring
      rw [hsplit]
      exact J.add_mem (J.mul_mem_right _ hr) (J.mul_mem_left _ hT)
  -- The ideal `J` contains the image of `𝔪`.
  have hmJ : ∀ r ∈ maximalIdeal R, algebraMap R (idealChart (maximalIdeal R) x) r ∈ J :=
    fun r hr => by
      have h' := Ideal.mem_map_of_mem (algebraMap R (idealChart (maximalIdeal R) x)) hr
      rw [map_idealChart_eq_span hx] at h'
      exact Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)) h'
  -- The ideal `J` is not the unit ideal: modulo `x`, the chart is `κ[T]` and `a/x` is `c + d T`.
  have h1 : (1 : idealChart (maximalIdeal R) x) ∉ J := by
    intro h1
    obtain ⟨α, β, hαβ⟩ := Ideal.mem_span_pair.mp h1
    obtain ⟨F, rfl⟩ := hsurj β
    rw [idealChartDiv_eq_add ha hy hq h] at hαβ
    have hval : φ (1 - F * (MvPolynomial.C c + MvPolynomial.C d * MvPolynomial.X 0)) =
        (α + φ F * idealChartDivSq hq x) * algebraMap R (idealChart (maximalIdeal R) x) x := by
      rw [map_sub, map_one, map_mul, map_add, map_mul, MvPolynomial.algHom_C,
        MvPolynomial.algHom_C, hX]
      linear_combination -hαβ
    have hmem : φ (1 - F * (MvPolynomial.C c + MvPolynomial.C d * MvPolynomial.X 0)) ∈
        Ideal.span {algebraMap R (idealChart (maximalIdeal R) x) x} := by
      rw [hval]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
    have hker : 1 - F * (MvPolynomial.C c + MvPolynomial.C d * MvPolynomial.X 0) ∈
        RingHom.ker (blowupChartQuotientHom x hy') := by
      rw [RingHom.mem_ker, blowupChartQuotientHom, RingHom.comp_apply,
        Ideal.Quotient.eq_zero_iff_mem]
      rw [hφ] at hmem
      exact hmem
    rw [ker_blowupChartQuotientHom hd' hg hy', RingHom.mem_ker, map_sub, map_one, map_mul, map_add,
      map_mul, MvPolynomial.map_C, MvPolynomial.map_C, MvPolynomial.map_X] at hker
    have hz : MvPolynomial.eval (fun _ : Fin 1 => residue R (-(c * e)))
        (MvPolynomial.C (residue R c) + MvPolynomial.C (residue R d) * MvPolynomial.X 0) = 0 := by
      simp only [map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      rw [← map_mul, ← map_add, show c + d * -(c * e) = 0 by linear_combination (-c) * he,
        map_zero]
    have h0 := congrArg (MvPolynomial.eval fun _ : Fin 1 => residue R (-(c * e))) hker
    rw [map_sub, map_one, map_mul, hz, mul_zero, sub_zero, map_zero] at h0
    exact one_ne_zero h0
  rw [Ideal.isMaximal_iff]
  refine ⟨h1, fun K z hJK hzJ hzK => ?_⟩
  obtain ⟨F, rfl⟩ := hsurj z
  obtain ⟨r, hr⟩ := hrep F
  by_cases hrm : r ∈ maximalIdeal R
  · exfalso
    apply hzJ
    have h' := J.add_mem hr (hmJ r hrm)
    rwa [sub_add_cancel] at h'
  · have hrK : algebraMap R (idealChart (maximalIdeal R) x) r ∈ K := by
      have h' := K.sub_mem hzK (hJK hr)
      rwa [sub_sub_cancel] at h'
    rw [Ideal.eq_top_of_isUnit_mem K hrK ((IsLocalRing.notMem_maximalIdeal.mp hrm).map _)]
    exact Submodule.mem_top

/-- Volume 4, Theorem 3.1.8, the point of a regular curve on `E`. Let `R` be a regular local ring of dimension 2 with `𝔪 = (u, v)`, and let `a = c u + d v + q` with `d` a unit and `q ∈ 𝔪²`. Then `E ∩ V₊(a t)` is one point, the point `(u, a/u)` of the chart `Spec R[𝔪/u]`. -/
theorem exceptionalLocus_inter_strictLocus_eq_singleton (hR : ringKrullDim R = 2) {u v a c d q : R}
    (hm : maximalIdeal R = Ideal.span {u, v}) (hu : u ∈ maximalIdeal R)
    (ha : a ∈ maximalIdeal R) (hq : q ∈ maximalIdeal R ^ 2) (hd : IsUnit d)
    (h : a = c * u + d * v + q) :
    exceptionalLocus (maximalIdeal R) ∩ strictLocus (maximalIdeal R) ha =
      {blowupSchemeChartι hu (⟨_, (isMaximal_span_idealChartDiv hR hm ha hq hd h).isPrime⟩ :
        PrimeSpectrum (idealChart (maximalIdeal R) u))} := by
  rw [← Set.inter_eq_left.mpr
      (exceptionalLocus_inter_strictLocus_subset_blowupSchemeChartOpen hm.symm hu ha hq hd h),
    exceptionalLocus_inter_strictLocus_inter_blowupSchemeChartOpen ha hu,
    zeroLocus_eq_singleton_of_isMaximal (isMaximal_span_idealChartDiv hR hm ha hq hd h)]
  exact Set.image_singleton

/-- Volume 4, Theorem 3.1.8, the gluing on points for a regular local ring of dimension 2. Let `𝔪 = (u, v)`. Then `E` is the image of `V(u)` in the chart `Spec R[𝔪/u]`, together with one more point `p`, which is not in that chart. The point `p` is the point `(v, u/v)` of the chart `Spec R[𝔪/v]`. -/
theorem exists_exceptionalLocus_eq_union_singleton (hR : ringKrullDim R = 2) {u v : R}
    (hm : maximalIdeal R = Ideal.span {u, v}) (hu : u ∈ maximalIdeal R)
    (hv : v ∈ maximalIdeal R) :
    ∃ p ∈ strictLocus (maximalIdeal R) hu, exceptionalLocus (maximalIdeal R) =
      blowupSchemeChartι hu ''
        PrimeSpectrum.zeroLocus {algebraMap R (idealChart (maximalIdeal R) u) u} ∪ {p} := by
  have h := exceptionalLocus_inter_strictLocus_eq_singleton hR (u := v) (v := u) (c := 0) (d := 1)
    (q := 0) (by rw [hm, Set.pair_comm]) hv hu (Ideal.zero_mem _) isUnit_one (by ring)
  refine ⟨_, (Set.singleton_subset_iff.mp h.ge).2, ?_⟩
  rw [← h, ← exceptionalLocus_inter_blowupSchemeChartOpen hu, ← Set.inter_union_distrib_left,
    strictLocus, Set.union_compl_self, Set.inter_univ]

end Regular

end Singularity.Algebra
